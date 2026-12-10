import GermanLegalLean.Statutes.BGB.Capacity
import GermanLegalLean.Statutes.BGB.KinshipAndParentage

namespace GermanLegalLean.BGB.MarriageImpediments

open KinshipAndParentage (KinshipFacts)

abbrev adultSource := "bgb.1303.1.marriage-requires-adulthood"
abbrev underSixteenSource := "bgb.1303.2.ineffective-marriage-before-age-sixteen"
abbrev incapacitySource := "bgb.1304.1.legal-incapacity-prevents-marriage"
abbrev priorUnionSource := "bgb.1306.1.existing-marriage-or-life-partnership-with-third-person"
abbrev descentSource := "bgb.1307.1.lineal-and-sibling-marriage-prohibited"
abbrev extinguishedSource := "bgb.1307.2.prohibition-survives-extinction-of-kinship-through-adoption"
abbrev adoptionSource := "bgb.1308.1.1.adoptive-kinship-ordinarily-precludes-marriage"
abbrev adoptionEndedSource := "bgb.1308.1.2.adoptive-marriage-impediment-ends-with-adoption"
abbrev waiverSource := "bgb.1308.2.1.family-court-may-exempt-side-line-adoptive-kin"
abbrev refusalSource := "bgb.1308.2.2.important-reasons-ordinarily-require-refusing-exemption"

private def premise (label : String) (e : Evidence) (refs : List String) : Guard := .fact label e refs
private def gap (label : String) (refs : List String) : Guard := premise label .unknown refs
private def matched (b : Bool) (label : String) (refs : List String) : Guard :=
  if b then .top else gap label refs

private def emit (id subject outcome : String) (refs : List String) (g : Guard)
    (when : Option Tick := none) : Branch String :=
  ⟨id,refs.eraseDups,subject,outcome,g,if g.established then when else none⟩

structure Key where
  marriage : String
  first : String
  second : String
  deriving BEq, Repr

def Key.contains (k : Key) (who : String) : Bool := who == k.first || who == k.second

structure Case where
  key : Key
  atTime : Tick
  asOf : Tick
  legalReviewConcernsThisMarriageAtThisTime : Evidence := .unknown
  pinnedRulesApply : Evidence := .unknown
  deriving Repr

def Case.scope (c : Case) (refs : List String) : Guard := .all [
  .check "Eheschließung und zwei verschiedene Beteiligte sind bezeichnet"
    (!c.key.marriage.isEmpty && !c.key.first.isEmpty && !c.key.second.isEmpty && c.key.first != c.key.second),
  .check "Eheschließung oder zum Stichtag geprüfte Eingehung liegt im beurteilten Zeitraum" (c.atTime ≤ c.asOf),
  premise "Genau diese Eheschließung und ihr rechtlich maßgeblicher Zeitpunkt werden geprüft"
    c.legalReviewConcernsThisMarriageAtThisTime refs,
  premise "Der gepinnte Wortlaut ist für diese Eheschließung maßgeblich" c.pinnedRulesApply refs]

structure PersonAt where
  marriage : Key
  person : String
  examinedAt : Tick
  ageAndCapacityAtThisTime : PersonFacts
  legallyAppliesToThisPerson : Evidence := .unknown
  deriving Repr

def PersonAt.scope (p : PersonAt) (c : Case) (refs : List String) : Guard := .all [
  c.scope refs,
  matched (p.marriage == c.key && c.key.contains p.person && p.examinedAt == c.atTime)
    "Befund über Lebensalter und Geschäftsfähigkeit betrifft dieselbe Person und den Zeitpunkt der konkreten Eheschließung" refs,
  premise "Lebensalter und geprüfte Umstände der Person sind rechtlich diesem Zeitpunkt zugeordnet"
    (if p.legallyAppliesToThisPerson == .no then .unknown else p.legallyAppliesToThisPerson) refs]

def PersonAt.useIfInScope (p : PersonAt) (c : Case) (refs : List String) (findings : Guard) : Guard :=
  let base := p.scope c refs
  if base.established then .all [base,findings] else base

def maturityRules (c : Case) (p : PersonAt) : List (Branch String) :=
  let refs := [adultSource,underSixteenSource]
  let facts := p.ageAndCapacityAtThisTime
  let age := some c.atTime
  [emit "1303-adulthood-required-for-marriage" p.person
     "Die Ehe darf wegen des festgestellten minderjährigen Alters nicht eingegangen werden."
     [adultSource] (p.useIfInScope c refs (.deny (facts.adult c.atTime))) age,
   emit "1303-under-sixteen-cannot-validly-enter-marriage" p.person
     "Mit der Person unter sechzehn Jahren kann zu diesem Zeitpunkt keine wirksame Ehe eingegangen werden."
     [underSixteenSource] (p.useIfInScope c refs (facts.ageTest c.atTime "unter sechzehn Jahren" (· < 16))) age]

def incapacityRule (c : Case) (p : PersonAt) : Branch String :=
  let refs := [incapacitySource]
  emit "1304-incapacity-prevents-entering-marriage" p.person
    "Die festgestellte Geschäftsunfähigkeit hindert diese Person an der Eingehung der Ehe."
    refs (p.useIfInScope c refs (p.ageAndCapacityAtThisTime.incapable c.atTime)) (some c.atTime)

inductive UnionKind where
  | marriage | lifePartnership | other | unknown | disputed
  deriving Repr

structure PriorUnion where
  marriage : Key
  existingUnion : String
  member : String
  thirdPerson : String
  checkedAt : Tick
  kind : UnionKind
  legallyExistsBetweenThesePeopleAtTheTime : Evidence := .unknown
  deriving Repr

def PriorUnion.qualifies (u : PriorUnion) (c : Case) : Guard :=
  let refs := [priorUnionSource]
  .all [c.scope refs,
    matched (u.marriage == c.key && u.checkedAt == c.atTime && c.key.contains u.member)
      "Frühere Verbindung und betroffene Person sind derselben Eheschließung und demselben Zeitpunkt zugeordnet" refs,
    .check "Die Verbindung besteht nach der Zuordnung zu einer dritten Person"
      (!u.existingUnion.isEmpty && u.existingUnion != c.key.marriage && !u.thirdPerson.isEmpty &&
        !c.key.contains u.thirdPerson),
    premise "Diese Verbindung besteht zwischen den bezeichneten Personen im Zeitpunkt der neuen Eheschließung rechtlich fort"
      u.legallyExistsBetweenThesePeopleAtTheTime refs,
    match u.kind with
    | .marriage | .lifePartnership => .top
    | .other => .bottom
    | .unknown => gap "Die frühere Verbindung ist als Ehe oder Lebenspartnerschaft rechtlich geprüft" refs
    | .disputed => premise "Rechtsart der früheren Verbindung ist streitig" .disputed refs]

def priorUnionRule (c : Case) (u : PriorUnion) : Branch String :=
  emit "1306-existing-union-with-third-party-prevents-marriage" u.member
    "Die noch bestehende Ehe oder Lebenspartnerschaft mit der dritten Person hindert die neue Eheschließung."
    [priorUnionSource] (u.qualifies c) (some c.atTime)

inductive KinshipPath where
  | lineal (facts : KinshipFacts)
  | siblings (facts : KinshipFacts)
  | other | unknown | disputed
  deriving Repr

private def KinshipPath.bound (p : KinshipFacts) (c : Case) (refs : List String) : Guard :=
  matched (p.first == c.key.first && p.second == c.key.second)
    "Die Abstammungswege verbinden die beiden Personen genau dieser Eheschließung" refs

def KinshipPath.qualifies (p : KinshipPath) (c : Case) (refs : List String) : Guard :=
  match p with
  | .lineal f => .all [bound f c refs,KinshipAndParentage.lineal f]
  | .siblings f => .all [bound f c refs,KinshipAndParentage.collateral f,
      .check "Beide Personen haben wenigstens einen unmittelbar gemeinsamen Elternteil"
        (f.sideFirstPath.steps.length == 1 && f.sideSecondPath.steps.length == 1)]
  | .other => .bottom
  | .unknown => gap "Gerade Linie oder Voll- beziehungsweise Halbgeschwisterschaft ist geprüft" refs
  | .disputed => premise "Verwandtschaftsverhältnis der beiden Personen ist streitig" .disputed refs

def KinshipPath.sideLine (p : KinshipPath) (refs : List String) : Guard :=
  match p with
  | .siblings _ => .top
  | .lineal _ | .other => .bottom
  | .unknown => gap "Adoptive Verwandtschaft besteht in der Seitenlinie" refs
  | .disputed => premise "Linie des adoptiven Verwandtschaftsverhältnisses ist streitig" .disputed refs

inductive DescentStatus where
  | subsists (proved : Evidence)
  | extinguishedByAdoption (identifiedAdoption : String) (proved : Evidence)
  | unknown | disputed
  deriving Repr

structure DescentReview where
  marriage : Key
  examinedAt : Tick
  ancestry : KinshipPath
  ancestryBasedOnDescent : Evidence := .unknown
  status : DescentStatus := .unknown
  deriving Repr

def DescentReview.extinguished (r : DescentReview) : Guard :=
  let refs := [extinguishedSource]
  match r.status with
  | .extinguishedByAdoption adoption e => .all [.check "Die das frühere Verwandtschaftsverhältnis beendende Annahme ist bezeichnet" !adoption.isEmpty,
      premise "Das bezeichnete Abstammungsverhältnis ist rechtlich durch genau diese Annahme als Kind erloschen" e refs]
  | .subsists .yes => .bottom
  | .subsists .disputed | .disputed => premise "Fortbestand oder Erlöschen des Verwandtschaftsverhältnisses ist streitig" .disputed refs
  | _ => gap "Fortbestand oder Erlöschen durch Annahme als Kind ist geprüft" refs

def DescentReview.prohibits (r : DescentReview) (c : Case) : Guard :=
  let refs := [descentSource,extinguishedSource]
  let subsists := match r.status with
    | .subsists e => premise "Das bezeichnete Verwandtschaftsverhältnis besteht zum Stichtag fort" e refs
    | .extinguishedByAdoption .. => .bottom
    | .unknown => gap "Fortbestand des Verwandtschaftsverhältnisses" refs
    | .disputed => premise "Fortbestand des Verwandtschaftsverhältnisses ist streitig" .disputed refs
  .all [c.scope refs,
    matched (r.marriage == c.key && r.examinedAt == c.atTime) "Abstammungsprüfung gehört zu genau dieser Eheschließung" refs,
    r.ancestry.qualifies c refs, premise "Die belegten Verwandtschaftswege beruhen auf der Abstammung der beiden Personen"
      r.ancestryBasedOnDescent refs,
    .any [subsists,r.extinguished]]

def descentRules (c : Case) (r : DescentReview) : List (Branch String) :=
  [emit "1307-prohibition-for-straight-line-and-siblings" c.key.marriage
    "Das Eheschließungsverbot erfasst Verwandte in gerader Linie sowie Voll- und Halbgeschwister."
    [descentSource] (r.prohibits c) (some c.atTime),
   emit "1307-prohibition-persists-after-adoption-ends-the-descent-relationship" c.key.marriage
    "Das Ehehindernis bleibt trotz des durch Annahme als Kind erloschenen Verwandtschaftsverhältnisses bestehen."
    [extinguishedSource] (.all [r.prohibits c,r.extinguished]) (some c.atTime)]

inductive AdoptionStatus where
  | ongoing (proved : Evidence)
  | dissolved (decision : String) (effectiveAt : Tick) (proved : Evidence)
  | unknown | disputed
  deriving Repr

structure AdoptiveReview where
  marriage : Key
  examinedAt : Tick
  ancestry : KinshipPath
  adoption : String
  kinshipWasEstablishedByThisAdoption : Evidence := .unknown
  status : AdoptionStatus := .unknown
  deriving Repr

def AdoptiveReview.scope (r : AdoptiveReview) (c : Case) (refs : List String) : Guard := .all [
  c.scope refs,
  matched (r.marriage == c.key && r.examinedAt == c.atTime) "Annahmeprüfung gehört zur konkreten Eheschließung und ihrem Zeitpunkt" refs,
  .check "Das die Verwandtschaft begründende Annahmeverhältnis ist bezeichnet" !r.adoption.isEmpty,
  r.ancestry.qualifies c refs,
  premise "Das einschlägige Verwandtschaftsverhältnis wurde rechtlich durch genau diese Annahme als Kind begründet"
    r.kinshipWasEstablishedByThisAdoption refs]

def AdoptiveReview.ended (r : AdoptiveReview) (c : Case) : Guard :=
  let refs := [adoptionEndedSource]
  match r.status with
  | .ongoing .yes => .bottom
  | .dissolved decision time .yes =>
    if decision.isEmpty then gap "Die wirksam auflösende Entscheidung ist bezeichnet" refs
    else .all [
      premise "Die bezeichnete Entscheidung löst das Annahmeverhältnis wirksam" .yes refs,
      .check "Das Annahmeverhältnis war bei der geprüften Eheschließung bereits aufgelöst" (time ≤ c.atTime)]
  | .ongoing .disputed | .dissolved _ _ .disputed | .disputed =>
    premise "Rechtsbestand des Annahmeverhältnisses zum Stichtag ist streitig" .disputed refs
  | _ => gap "Fortbestand oder wirksame Auflösung des Annahmeverhältnisses wurde für den Stichtag geprüft" refs

def AdoptiveReview.ordinaryBar (r : AdoptiveReview) (c : Case) : Guard :=
  .all [r.scope c [adoptionSource],.deny (r.ended c)]

def adoptiveRules (c : Case) (r : AdoptiveReview) : List (Branch String) :=
  [emit "1308-adoptive-impediment-is-the-statutory-default" c.key.marriage
    "Wegen der durch Annahme als Kind begründeten Verwandtschaft soll die Ehe grundsätzlich unterbleiben."
    [adoptionSource] (r.ordinaryBar c) (some c.atTime),
   emit "1308-dissolved-adoption-removes-adoptive-impediment" c.key.marriage
    "Das Annahmeverhältnis ist bereits aufgelöst. Das hieraus abgeleitete Ehehindernis entfällt."
    [adoptionEndedSource] (.all [r.scope c [adoptionEndedSource],r.ended c]) (some c.atTime)]

structure WaiverApplication where
  marriage : Key
  adoption : String
  applicant : String
  court : String
  application : String
  appliedAt : Tick
  legallySubmittedToCompetentFamilyCourt : Evidence := .unknown
  importantReasonsAgainstMarriage : Evidence := .unknown
  legallyJustifiedDepartureFromOrdinaryRefusal : Evidence := .unknown
  deriving Repr

def WaiverApplication.qualifies (w : WaiverApplication) (c : Case) (r : AdoptiveReview) : Guard :=
  let refs := [waiverSource]
  .all [r.ordinaryBar c,r.ancestry.sideLine refs,
    matched (w.marriage == c.key && w.adoption == r.adoption && c.key.contains w.applicant)
      "Antrag, künftige Ehegatten und Annahmeverhältnis sind eindeutig verbunden" refs,
    .check "Antrag und Familiengericht sind bezeichnet und die Antragstellung liegt spätestens bei der Eheschließung"
      (!w.court.isEmpty && !w.application.isEmpty && w.appliedAt ≤ c.atTime),
    premise "Antrag eines künftigen Ehegatten ist bei dem zuständigen Familiengericht wirksam gestellt"
      w.legallySubmittedToCompetentFamilyCourt refs]

def WaiverApplication.reasons (w : WaiverApplication) : Guard :=
  premise "Der Eingehung dieser Ehe stehen wichtige Gründe entgegen" w.importantReasonsAgainstMarriage [refusalSource]

def waiverRules (c : Case) (r : AdoptiveReview) (w : WaiverApplication) : List (Branch String) :=
  let base := w.qualifies c r
  let exception := premise "Eine Abweichung von der gesetzlich vorgesehenen Versagung ist im konkreten Fall rechtlich begründet"
    w.legallyJustifiedDepartureFromOrdinaryRefusal [refusalSource]
  [emit "1308-family-court-may-grant-waiver-for-side-line-adoptive-kin" c.key.marriage
    "Das Familiengericht kann im geprüften Fall die Befreiung für die seitlich verwandten künftigen Ehegatten erteilen."
    [waiverSource] (.all [base,.any [.deny w.reasons,exception]]) (some w.appliedAt),
   emit "1308-important-reasons-ordinarily-require-denial-of-waiver" c.key.marriage
    "Aufgrund der wichtigen Gründe soll das Familiengericht die Befreiung versagen."
    [refusalSource] (.all [base,w.reasons,.deny exception]) (some w.appliedAt)]

namespace Examples

private def c : Case := ⟨⟨"Eheakte H8","Mara","Nuri"⟩,90,110,.yes,.yes⟩
private def person (age : Nat) : PersonAt :=
  ⟨c.key,c.key.first,c.atTime,{completedAge := some age,pathologicalDisorder := .no,freeChoiceExcluded := .no},.yes⟩
private def incapacitated := {person 28 with
  ageAndCapacityAtThisTime := {
    completedAge := some 28
    pathologicalDisorder := .yes
    freeChoiceExcluded := .yes
    transientByNature := .no }}
private def temporary := {incapacitated with ageAndCapacityAtThisTime.transientByNature := .yes}
private def union (kind : UnionKind := .marriage) : PriorUnion :=
  ⟨c.key,"Verbindung V9",c.key.second,"Pepi",c.atTime,kind,.yes⟩

private def straight : KinshipPath :=
  .lineal {
    first := c.key.first
    second := c.key.second
    straightPath := ⟨c.key.second,[⟨"Elternteil",.yes⟩,⟨c.key.first,.yes⟩]⟩ }

private def siblings : KinshipPath :=
  .siblings {
    first := c.key.first
    second := c.key.second
    sideFirstPath := ⟨c.key.first,[⟨"Gemeinsamer Elternteil",.yes⟩]⟩
    sideSecondPath := ⟨c.key.second,[⟨"Gemeinsamer Elternteil",.yes⟩]⟩
    noStraightLine := .yes }

private def descent (p : KinshipPath) (s : DescentStatus := .subsists .yes) : DescentReview :=
  ⟨c.key,c.atTime,p,.yes,s⟩
private def adoptive : AdoptiveReview := ⟨c.key,c.atTime,siblings,"Annahme A3",.yes,.ongoing .yes⟩
private def waiver (reasons : Evidence := .no) : WaiverApplication :=
  ⟨c.key,adoptive.adoption,c.key.first,"Familiengericht","Befreiungsantrag B1",71,.yes,reasons,.no⟩

private def status (rows : List (Branch String)) (id : String) (polarity : Bool := true) : Bool :=
  rows.any (fun r => r.id == id && r.guard.established polarity)

private def undecided (g : Guard) : Bool := !g.established && !g.established false

set_option maxHeartbeats 8500000
set_option maxRecDepth 12000

theorem maturity_distinguishes_under_sixteen_from_minors_who_are_at_least_sixteen :
    let prohibition := "1303-adulthood-required-for-marriage"
    let ineffective := "1303-under-sixteen-cannot-validly-enter-marriage"
    status (maturityRules c (person 15)) prohibition = true ∧
    status (maturityRules c (person 15)) ineffective = true ∧
    status (maturityRules c (person 16)) prohibition = true ∧
    status (maturityRules c (person 16)) ineffective false = true ∧
    status (maturityRules c (person 18)) prohibition false = true ∧
    let wrongTime := {(person 18) with examinedAt := c.asOf}
    (maturityRules c wrongTime).all (undecided ·.guard) ∧
    undecided (incapacityRule c {incapacitated with examinedAt := c.asOf}).guard := by decide

theorem incapacity_and_an_existing_union_require_the_correct_facts_at_celebration :
    (incapacityRule c incapacitated).supported = true ∧
    (incapacityRule c temporary).guard.established false = true ∧
    (priorUnionRule c (union .marriage)).supported = true ∧
    (priorUnionRule c (union .lifePartnership)).supported = true ∧
    (priorUnionRule c {union .marriage with legallyExistsBetweenThesePeopleAtTheTime := .no}).guard.established false = true ∧
    (priorUnionRule c {union .marriage with thirdPerson := c.key.first}).guard.established false = true := by decide

theorem descent_in_a_straight_line_or_through_a_common_parent_persists_as_marriage_impediment :
    ((descent straight).prohibits c).established = true ∧
    ((descent siblings).prohibits c).established = true ∧
    ((descent siblings (.extinguishedByAdoption "Annahme A3" .yes)).prohibits c).established = true ∧
    ((descent .other).prohibits c).established false = true := by decide

theorem adoptive_impediment_and_waiver_depend_on_the_kind_and_current_status_of_kinship :
    let can := "1308-family-court-may-grant-waiver-for-side-line-adoptive-kin"
    let refusal := "1308-important-reasons-ordinarily-require-denial-of-waiver"
    (adoptive.ordinaryBar c).established = true ∧
    ({adoptive with status := .dissolved "Gerichtsbeschluss D2" 85 .yes}.ordinaryBar c).established false = true ∧
    ({adoptive with status := .dissolved "Gerichtsbeschluss D2" 96 .yes}.ordinaryBar c).established = true ∧
    undecided ({adoptive with status := .dissolved "Noch unbelegter Gerichtsentscheid D3" 96 .unknown}.ordinaryBar c) ∧
    undecided ({adoptive with status := .dissolved "Noch unbelegter Gerichtsentscheid D3" 85 .unknown}.ordinaryBar c) ∧
    status (waiverRules c adoptive (waiver .no)) can = true ∧
    status (waiverRules c {adoptive with ancestry := straight} (waiver .no)) can false = true ∧
    status (waiverRules c adoptive (waiver .yes)) refusal = true ∧
    status (waiverRules c adoptive {waiver .yes with legallyJustifiedDepartureFromOrdinaryRefusal := .yes}) can = true := by decide

private def demo (id description : String) (r : List (Branch String)) : PackageCase :=
  ⟨"MI-" ++ id,description,r,some c.asOf,[],[]⟩

def cases : List PackageCase := [
  demo "BELOW-SIXTEEN" "Bei der geplanten Eheschließung hat Mara das sechzehnte Lebensjahr noch nicht vollendet."
    (maturityRules c (person 15)),
  demo "SIXTEEN-BUT-STILL-MINOR" "Bei der geplanten Eheschließung hat Mara das sechzehnte Lebensjahr bereits vollendet und ist minderjährig."
    (maturityRules c (person 16)),
  demo "AGE-AT-DIFFERENT-TIME" "Das belegte Alter von achtzehn Jahren betrifft erst einen späteren Prüfzeitpunkt."
    (maturityRules c {person 18 with examinedAt := c.asOf}),
  demo "LASTING-INCAPACITY" "Bei der Eheschließung schließt eine nicht ihrer Natur nach vorübergehende krankhafte Störung die freie Willensbestimmung aus."
    [incapacityRule c incapacitated],
  demo "TEMPORARY-STATE" "Die konkrete Störung ist ihrer Natur nach vorübergehend. Der Befund prüft § 1304."
    [incapacityRule c temporary],
  demo "EXISTING-MARRIAGE-AND-LIFE-PARTNERSHIP" "Je ein eigenständig geprüfter Fall einer noch bestehenden Ehe oder Lebenspartnerschaft mit einer dritten Person."
    [priorUnionRule c (union .marriage),priorUnionRule c (union .lifePartnership)],
  demo "DISSOLVED-PRIOR-UNION" "Die frühere Ehe mit der dritten Person ist bereits wirksam beendet."
    [priorUnionRule c {union .marriage with legallyExistsBetweenThesePeopleAtTheTime := .no}],
  demo "LINEAL-GRANDPARENT" "Die beiden Beteiligten sind nach überprüfter Abstammung in gerader Linie verwandt."
    (descentRules c (descent straight)),
  demo "HALF-SIBLINGS-AFTER-ADOPTION" "Die rechtliche Verwandtschaft der Halbgeschwister ist infolge einer Annahme als Kind erloschen."
    (descentRules c (descent siblings (.extinguishedByAdoption "Annahme A3" .yes))),
  demo "ADOPTIVE-SIBLINGS" "Die Geschwisterstellung beruht auf der fortbestehenden Annahme als Kind. Der Befreiungsantrag ist gestellt."
    (adoptiveRules c adoptive ++ waiverRules c adoptive (waiver .no)),
  demo "ADOPTION-DISSOLVED" "Das für die Verwandtschaft maßgebliche Annahmeverhältnis ist vor der Eheschließung wirksam aufgelöst."
    (adoptiveRules c {adoptive with status := .dissolved "Gerichtsbeschluss D2" 85 .yes}),
  demo "UNCONFIRMED-DISSOLUTION" "Der angegebene Zeitpunkt einer möglichen späteren Auflösung ist nicht durch eine wirksame Entscheidung belegt."
    (adoptiveRules c {adoptive with status := .dissolved "Noch unbelegter Gerichtsentscheid D3" 96 .unknown}),
  demo "WAIVER-FOR-LINEAL-ADOPTIVE-KIN" "Die adoptive Verwandtschaft besteht in gerader Linie."
    (waiverRules c {adoptive with ancestry := straight} (waiver .no)),
  demo "IMPORTANT-REASONS-AGAINST-WAIVER" "Bei einem Befreiungsantrag für die adoptive Seitenlinie stehen der Eheschließung wichtige Gründe entgegen."
    (waiverRules c adoptive (waiver .yes))
]

end Examples

def package : Package :=
  ⟨"marriage-impediments","Ehemündigkeit, Geschäftsunfähigkeit und Ehehindernisse (§§ 1303–1304 und 1306–1308 BGB)",Examples.cases⟩

end GermanLegalLean.BGB.MarriageImpediments
