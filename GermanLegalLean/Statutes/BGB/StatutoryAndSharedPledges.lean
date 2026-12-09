import GermanLegalLean.Statutes.BGB.PledgeEnding
import GermanLegalLean.Statutes.BGB.OrdinaryPledgeSaleAuthority

namespace GermanLegalLean.BGB.StatutoryAndSharedPledges

open AvoidanceGrounds (Moment Observation)
open PledgeIncidentsAndCare (PledgeKey)
open OrdinaryPledgeSaleAuthority (ClaimForm MatureClaim)
open OwnershipProtectionAndCoownership (FractionalOwnership)

abbrev statutorySource := "bgb.1257.1.corresponding-application-to-statutory-pledges"
abbrev powersSource := "bgb.1258.1.1.pledgee-exercises-management-and-use-powers"
abbrev beforeSaleSource := "bgb.1258.2.1.joint-dissolution-demand-before-sale-authority"
abbrev afterSaleSource := "bgb.1258.2.2.pledgee-alone-may-demand-after-sale-authority"
abbrev agreementSource := "bgb.1258.2.2.pledgee-not-bound-by-exclusion-or-notice-period"
abbrev substitutionSource := "bgb.1258.3.1.pledge-attaches-to-objects-replacing-the-share"
abbrev retentionSource := "bgb.1258.4.1.pledgees-share-sale-authority-unaffected"

private def fact (label : String) (e : Evidence) (refs : List String) : Guard := .fact label e refs
private def gap (label : String) (refs : List String) : Guard := fact label .unknown refs
private def tick (o : Observation) : Option Tick := o.when?.bind Moment.tick?
private def before (a b : Moment) : Bool := a.noLaterThan b && !b.noLaterThan a
private def same (a b : Moment) : Bool := a.noLaterThan b && b.noLaterThan a

private def compareAt (l r : Observation) (accept : Moment → Moment → Bool)
    (label : String) (refs : List String) : Guard :=
  match l, r with
  | .occurred a, .occurred b => .check label (accept a b)
  | .disputed, _ | _, .disputed => fact label .disputed refs
  | .absent, _ | _, .absent => fact label .no refs
  | _, _ => gap label refs

private def sameTime (l r : Observation) : Bool :=
  match l, r with
  | .occurred a, .occurred b => same a b
  | _, _ => false

private def emit (id : String) (refs : List String) (subject result : String) (guard : Guard)
    (when : Option Tick := none) : Branch String :=
  ⟨id, refs.eraseDups, subject, result, guard, if guard.established then when else none⟩

inductive PledgeOrigin where
  | statutory (applicableProvision : String) (aroseByForceOfLaw : Evidence)
  | transactional (directlyGrantedByAgreement : Evidence)
  | unknown | disputed
  deriving Repr

structure StatutoryPledge where
  pledge : PledgeKey
  thing : Possession.Thing
  claim : String
  creditor : String
  created : Observation
  atTime : Observation
  asOf : Moment
  origin : PledgeOrigin
  identifiedSecurityPositionForThisClaim : Evidence := .unknown
  pinnedRegimeApplies : Evidence := .unknown
  deriving Repr

def StatutoryPledge.extension (s : StatutoryPledge) : Guard :=
  let refs := [statutorySource]
  .all [.check "Pfand, Gegenstand, Sicherungsforderung und Gläubiger sind bestimmt"
      (!s.pledge.id.isEmpty && s.pledge.object.thing == s.thing.id && !s.claim.isEmpty && !s.creditor.isEmpty),
    s.thing.identified, s.thing.isKind .movable statutorySource,
    s.atTime.seen s.asOf "Feststellung der zugeordneten Pfandposition" refs,
    s.created.seen s.asOf "Maßgeblicher Zeitpunkt der Pfandentstehung" refs,
    compareAt s.created s.atTime Moment.noLaterThan "Pfand ist beim Bezugspunkt bereits entstanden" refs,
    fact "Das gesetzliche Pfandrecht sichert genau die bezeichnete Forderung im geprüften Umfang" s.identifiedSecurityPositionForThisClaim refs,
    fact "Der gepinnte Wortlaut ist für die konkrete Pfandfrage anwendbar" s.pinnedRegimeApplies refs,
    match s.origin with
    | .statutory provision verified => .all [.check "Gesetzlicher Entstehungsgrund ist bezeichnet" !provision.isEmpty,
        fact s!"Die Voraussetzungen für die Entstehung gerade dieses Pfandrechts nach {provision} liegen vor" verified refs]
    | .transactional verified => .all [.deny (fact "Pfandrecht ist rechtsgeschäftlich bestellt" verified refs),
        gap "Eigenständiges gesetzliches Entstehen dieses Pfandrechts" refs]
    | .unknown => gap "Gesetzlicher Entstehungstatbestand des Pfandrechts" refs
    | .disputed => fact "Gesetzlicher oder rechtsgeschäftlicher Entstehungstatbestand ist streitig" .disputed refs]

structure CorrespondingRule where
  pledge : PledgeKey
  claim : String
  sectionNumber : Nat
  issue : String
  reviewedAt : Observation
  applicableInTheAdaptedForm : Evidence := .unknown
  deriving Repr

def CorrespondingRule.applies (r : CorrespondingRule) (s : StatutoryPledge) : Guard :=
  let refs := [statutorySource]
  if r.pledge != s.pledge || r.claim != s.claim || !sameTime r.reviewedAt s.atTime then
    gap "Prüfung der entsprechenden Anwendung für dasselbe Pfand und dieselbe Frage" refs
  else .all [s.extension,
    .check "Konkret bezeichnete Vorschrift des Pfandrechts und ihre Einzelfrage sind bestimmt"
      (1204 ≤ r.sectionNumber && r.sectionNumber ≤ 1259 && r.sectionNumber != 1257 && !r.issue.isEmpty),
    fact "Diese einzelne Vorschrift greift in der rechtlich angepassten Anwendung auf das gesetzliche Pfandrecht"
      r.applicableInTheAdaptedForm refs]

structure StatutoryDebtLoss where
  pledge : PledgeKey
  claim : String
  atTime : Observation
  claimHasFullyExtinguished : Evidence := .unknown
  deriving Repr

def statutoryReferenceRules (s : StatutoryPledge) (r : CorrespondingRule)
    (ending : Option StatutoryDebtLoss := none) : List (Branch String) :=
  let refs := [statutorySource]
  let applicable := r.applies s
  let declaration := [emit "1257-contractual-pledge-provisions-apply-correspondingly" refs s.pledge.id
      "Auf das kraft Gesetzes entstandene Pfandrecht finden die Vorschriften zum rechtsgeschäftlich bestellten Pfandrecht entsprechende Anwendung."
      s.extension (tick s.atTime),
    emit "1257-identified-pledge-rule-applies-in-adapted-form" refs s.pledge.id
      s!"§ {r.sectionNumber} ist im konkret bezeichneten rechtlich beurteilten Umfang entsprechend anwendbar." applicable (tick r.reviewedAt)]
  declaration ++ match ending with
  | none => []
  | some d =>
    let extinctionRefs := [statutorySource, PledgeEnding.dependencySource]
    let endingGuard := if r.sectionNumber != 1252 || d.pledge != s.pledge || d.claim != s.claim then
      gap "Erlöschensbefund mit Zuordnung zur entsprechenden Anwendung von § 1252" extinctionRefs
    else .all [d.atTime.seen s.asOf "Nachweis des vollständigen Forderungserlöschens" extinctionRefs,
      compareAt s.atTime d.atTime Moment.noLaterThan "Erlöschen bezieht sich auf die vorher identifizierte gesetzliche Pfandposition" extinctionRefs,
      fact "Die durch das gesetzliche Pfandrecht gesicherte Forderung ist in vollem Umfang erloschen" d.claimHasFullyExtinguished extinctionRefs]
    [emit "1257-1252-statutory-pledge-extinguishes-with-its-claim" extinctionRefs s.pledge.id
      "Das gesetzliche Pfandrecht erlischt entsprechend § 1252 mit der eindeutig zugeordneten Forderung." (.all [applicable, endingGuard]) (tick d.atTime)]

/-- Die Bestellungsprüfung für ganze Sachen nimmt einen einzelnen Anteil nicht an.
    Deshalb ist Entstehung und Bestand des konkreten Anteilspfands eine nach Zeit und
    Rechtsposition gebundene rechtliche Eingabe. -/
structure ShareSecurityAt where
  key : PledgeKey
  claim : String
  holder : String
  created : Observation
  atTime : Observation
  asOf : Moment
  createdUnderTheApplicableLaw : Evidence := .unknown
  heldAndSecuresThisClaimAtTheSnapshot : Evidence := .unknown
  pinnedRegimeApplies : Evidence := .unknown
  deriving Repr

def ShareSecurityAt.guard (s : ShareSecurityAt) (refs : List String) : Guard := .all [
  .check "Pfandrecht, Sache, Anteil, Forderung und Pfandgläubiger sind identifiziert"
    (!s.key.id.isEmpty && !s.key.object.thing.isEmpty && (s.key.object.share.any (!·.isEmpty)) &&
      !s.claim.isEmpty && !s.holder.isEmpty),
  s.created.seen s.asOf "Festgestellter maßgeblicher Zeitpunkt der Entstehung des Anteilspfands" refs,
  s.atTime.seen s.asOf "Zeitpunkt, auf den sich die Feststellung der Anteilspfandposition bezieht" refs,
  compareAt s.created s.atTime Moment.noLaterThan "Das Anteilspfandrecht ist am Bezugspunkt bereits entstanden" refs,
  fact "Entstehung des Pfandrechts an genau diesem Bruchteil ist rechtlich festgestellt" s.createdUnderTheApplicableLaw refs,
  fact "Pfandrecht am Bruchteil steht dem bezeichneten Gläubiger zu und sichert an diesem Zeitpunkt genau diese Forderung"
    s.heldAndSecuresThisClaimAtTheSnapshot refs,
  fact "Der gepinnte Wortlaut ist für diese konkrete Pfandfrage anwendbar" s.pinnedRegimeApplies refs]

structure SharePledge where
  security : ShareSecurityAt
  ownership : FractionalOwnership
  pledgingCoowner : String
  share : String
  identifiesExactCoownerShare : Evidence := .unknown
  deriving Repr

def SharePledge.scope (s : SharePledge) (refs : List String) : Guard :=
  let duplicate := s.ownership.owners.any fun a => a.id == s.share && a.person != s.pledgingCoowner && a.legallyHeldAtSnapshot == .yes
  .all [s.security.guard refs, s.ownership.scope,
    s.ownership.thing.isKind .movable powersSource,
    .check "Pfandobjekt ist der bezeichnete Bruchteil an derselben gemeinschaftlichen Sache"
      (!s.share.isEmpty && s.security.key.object.share == some s.share && s.security.key.object.thing == s.ownership.thing.id),
    (match tick s.security.atTime with
     | some t => if t == s.ownership.asOf then .top else gap "Miteigentumsbefund zum selben Zeitpunkt wie die Pfandposition" refs
     | none => gap "Maßgeblicher Zeitpunkt der Beurteilung des Anteils" refs),
    (if duplicate then fact "Person des Inhabers genau dieses Anteils ist widersprüchlich angegeben" .disputed refs
      else s.ownership.shareGuard s.pledgingCoowner s.share powersSource),
    fact "Genau der Anteil dieser Person ist rechtlich als Gegenstand des Pfandrechts geprüft" s.identifiesExactCoownerShare refs]

inductive CommunityPowerKind where
  | administration | modeOfUse | other | unknown | disputed
  deriving Repr

structure CommunityPower where
  pledge : PledgeKey
  coowner : String
  holder : String
  id : String
  atTime : Observation
  kind : CommunityPowerKind
  individualPowerFromThisCommunity : Evidence := .unknown
  deriving Repr

def communityPowerRule (s : SharePledge) (p : CommunityPower) : Branch String :=
  let refs := [powersSource]
  let condition := if p.pledge != s.security.key || p.coowner != s.pledgingCoowner || p.holder != s.security.holder ||
      !sameTime p.atTime s.security.atTime then gap "Ausübung desselben Gemeinschaftsrechts durch den zugeordneten Pfandgläubiger" refs
    else .all [s.scope refs, .check "Ein einzelnes Gemeinschaftsrecht ist als Gegenstand der Ausübung bezeichnet" !p.id.isEmpty,
      fact "Das konkrete Recht steht für diesen Anteil aus der Gemeinschaft der Miteigentümer zu" p.individualPowerFromThisCommunity refs,
      match p.kind with
      | .administration | .modeOfUse => .top
      | .other => .bottom
      | .unknown => gap "Bezug des bestimmten Rechts auf Verwaltung oder Benutzungsart" refs
      | .disputed => fact "Zuordnung zu Verwaltung oder Benutzungsart ist streitig" .disputed refs]
  emit "1258-pledgee-exercises-owned-administration-or-use-power" refs p.id
    "Der Pfandgläubiger übt anstelle des Miteigentümers das bezeichnete Recht aus der Gemeinschaft zur Verwaltung oder zur Art der Benutzung aus."
    condition (tick p.atTime)

/-- §§ 1204 und 1228 werden für denselben Bruchteil und dieselbe Forderung geprüft.
    `ClaimForm` und `MatureClaim` behalten die Bedeutung aus der Prüfung ganzer Sachen. -/
structure ShareSaleAuthority where
  security : ShareSecurityAt
  form : ClaimForm
  maturity : MatureClaim
  deriving Repr

def ShareSaleAuthority.guard (f : ShareSaleAuthority) : Guard :=
  let refs := [OrdinaryPledgeSaleAuthority.maturitySource, OrdinaryPledgeSaleAuthority.monetarySource]
  let due := Guard.all [.check "Fälligkeit betrifft dieselbe gesicherte Forderung und eine bezeichnete Geldforderung"
      (f.maturity.securedClaim == f.security.claim && !f.maturity.particularMoneyClaim.isEmpty),
    match f.maturity.extent with
    | .full | .part => .all [.check "Der konkret festgestellte fällige Betrag ist positiv" f.maturity.outstandingDue.positive,
        f.maturity.dueSince.seen f.security.asOf "Festgestellter Beginn der Fälligkeit" refs,
        compareAt f.maturity.dueSince f.security.atTime Moment.noLaterThan "Forderung ist am Beurteilungszeitpunkt fällig" refs,
        fact "Die Fälligkeit besteht in genau diesem Umfang zum Beurteilungszeitpunkt" f.maturity.provenAtThisReferenceTime refs]
    | .notDue => .bottom
    | .unknown => gap "Fälligkeit der gesicherten Forderung im Ganzen oder zu einem Teil" refs
    | .disputed => fact "Fälligkeit für diese Forderung ist streitig" .disputed refs]
  let money := match f.form with
    | .originallyForMoney verified => .all [
        .check "Die von Anfang an geschuldete Geldforderung ist genau die Sicherungsforderung"
          (f.maturity.particularMoneyClaim == f.security.claim),
        fact "Festgestellter Geldcharakter derselben von Anfang an bestehenden Forderung" verified refs]
    | .convertedToMoney c =>
      if c.pledge != f.security.key || c.earlierClaim != f.security.claim || c.monetaryClaim != f.maturity.particularMoneyClaim then
        gap "Umwandlung der gerade durch diesen Anteil gesicherten Forderung in die fällige Geldforderung" refs
      else .all [compareAt c.conversion f.security.atTime Moment.noLaterThan "Geprüfte Umwandlung liegt bereits vor" refs,
        fact "Die konkrete Forderung lautete vor der Umwandlung auf einen anderen Gegenstand als Geld" c.formerlyNonMonetary refs,
        fact "Wirksam entstandene Geldforderung bleibt durch genau dieses Anteilspfand gesichert" c.monetaryClaimContinuesUnderThisSecurity refs,
        match c.conversion, f.maturity.dueSince with
        | .occurred converted, .occurred maturity =>
          if before maturity converted then
            fact "Frühere Fälligkeit gilt rechtlich auch beim umgewandelten Geldsurrogat" c.preconversionMaturityLegallyCarriesOver refs
          else .top
        | _, _ => gap "Bestimmte zeitliche Beziehung der Umwandlung und der Fälligkeit" refs]
    | .remainsNonMonetary verified => .all [
        .deny (fact "Gesicherte Forderung besteht weiterhin als Forderung auf einen anderen Gegenstand als Geld" verified refs),
        gap "Umwandlung in die fällige Geldforderung" refs]
    | .unknown => gap "Rechtlich einschlägiger Geldcharakter der Sicherungsforderung" refs
    | .disputed => fact "Geldcharakter der konkret gesicherten Forderung ist streitig" .disputed refs
  .all [f.security.guard refs, due, money]

def SharePledge.ordinaryAuthority (s : SharePledge) (a : ShareSaleAuthority) (refs : List String) : Guard :=
  if a.security.key != s.security.key || a.security.claim != s.security.claim || a.security.holder != s.security.holder then
    gap "Verkaufsbefugnis zu diesem Anteil, dieser Forderung und diesem Pfandgläubiger" refs
  else
    match s.security.created, a.security.created with
    | .occurred creation, .occurred claimedCreation =>
      if same creation claimedCreation then
        .all [a.guard,
          a.security.atTime.seen s.security.asOf "Beleg der Verkaufsberechtigung liegt im bewerteten Zeitraum" refs,
          compareAt s.security.created a.security.atTime Moment.noLaterThan
            "Der Befund zur Verkaufsberechtigung liegt zeitlich nach oder bei der zugeordneten Entstehung des Anteilspfands" refs]
      else fact s!"Dasselbe Anteilspfand hat in den Feststellungen widersprüchliche Entstehungsdaten ({creation.display}, {claimedCreation.display})"
        .disputed refs
    | .disputed, _ | _, .disputed => fact "Entstehungszeit desselben Anteilspfands ist streitig" .disputed refs
    | _, _ => gap "Sicherungsposition und Verkaufsbefugnis sind an das gleiche belegte Entstehungsereignis gebunden" refs

structure AssessedAuthority where
  pledge : PledgeKey
  claim : String
  holder : String
  basis : String
  arose : Observation
  legalSaleAuthorityForThatShare : Evidence := .unknown
  deriving Repr

def AssessedAuthority.qualifies (a : AssessedAuthority) (s : SharePledge) (refs : List String) : Guard :=
  if a.pledge != s.security.key || a.claim != s.security.claim || a.holder != s.security.holder then
    gap "Geprüfte Rechtsgrundlage der Verkaufsbefugnis für denselben Anteil, dieselbe Forderung und dieselbe Person" refs
  else .all [.check "Rechtsgrundlage der konkret beurteilten Verkaufsbefugnis ist bezeichnet" !a.basis.isEmpty,
    a.arose.seen s.security.asOf "Belegter Eintritt der konkret geprüften Verkaufsberechtigung" refs,
    compareAt s.security.created a.arose Moment.noLaterThan "Verkaufsbefugnis betrifft das bereits entstandene Anteilspfandrecht" refs,
    fact "Der Pfandgläubiger ist für diese Sicherungsforderung zum Verkauf dieses Anteils berechtigt" a.legalSaleAuthorityForThatShare refs]

inductive SaleStage where
  | beforeAuthority (noRelevantAuthorityHasArisen : Evidence)
  | afterOrdinaryAuthority (authority : ShareSaleAuthority) (orderAtSameTime : Evidence)
  | afterIndividuallyAssessedAuthority (authority : AssessedAuthority) (orderAtSameTime : Evidence)
  | unknown | disputed
  deriving Repr

private def SaleStage.guards (g : SaleStage) (s : SharePledge) : Guard × Guard :=
  let refs := [beforeSaleSource, afterSaleSource]
  let notBefore := gap "Fehlender eigenständiger Nachweis zum Zeitraum vor Eintritt der Verkaufsbefugnis" refs
  let notAfter := gap "Verkaufsberechtigung ist rechtlich für diesen Zeitpunkt zu prüfen" refs
  let byNow (o : Observation) (ordering : Evidence) :=
    if sameTime o s.security.atTime then fact "Verkaufsbefugnis ist in dieser gleichen Zeitmarke bereits vor oder mit der Ausübung wirksam eingeordnet" ordering refs
    else compareAt o s.security.atTime Moment.noLaterThan "Verkaufsbefugnis ist zur Aufhebungsprüfung bereits eingetreten" refs
  match g with
  | .beforeAuthority prior =>
    let notYet := fact "Verkaufsberechtigung ist für diesen Anteil bis zur Prüfzeit nachweislich noch nicht eingetreten" prior refs
    (notYet, .all [.deny notYet, notAfter])
  | .afterOrdinaryAuthority f ordered =>
    let completed := .all [s.ordinaryAuthority f refs, byNow f.security.atTime ordered]
    (.all [.deny completed, notBefore], completed)
  | .afterIndividuallyAssessedAuthority a ordered =>
    let completed := Guard.all [a.qualifies s refs, byNow a.arose ordered]
    (.all [.deny completed, notBefore], completed)
  | .unknown => (notBefore, notAfter)
  | .disputed => (fact "Früherer Eintritt der Verkaufsberechtigung ist streitig" .disputed refs,
      fact "Eintritt der Verkaufsberechtigung ist streitig" .disputed refs)

inductive DemandActors where
  | joint (coownerAndPledgeeActJointly : Evidence)
  | pledgeeAlone | coownerAlone | unknown | disputed
  deriving Repr

inductive RestrictionKind where
  | permanentExclusion | temporaryExclusion | noticePeriod
  deriving Repr

structure DissolutionDemand where
  pledge : PledgeKey
  coowner : String
  pledgee : String
  operation : String
  when : Observation
  actors : DemandActors := .unknown
  otherwiseLegalAndEffectiveForThisCommunity : Evidence := .unknown
  deriving Repr

structure PartitionRestriction where
  pledge : PledgeKey
  id : String
  type : RestrictionKind
  assessedAt : Observation
  agreedByCoownersForThisCommunity : Evidence := .unknown
  deriving Repr

def dissolutionDemandRules (s : SharePledge) (stage : SaleStage) (d : DissolutionDemand)
    (restriction : Option PartitionRestriction := none) : List (Branch String) :=
  let (prior, after) := stage.guards s
  let refs := [beforeSaleSource, afterSaleSource]
  let base := s.scope refs
  let actual := if d.pledge != s.security.key || d.coowner != s.pledgingCoowner || d.pledgee != s.security.holder ||
      !sameTime d.when s.security.atTime then gap "Konkretes Verlangen für dieselbe Gemeinschaft und die betreffenden Personen" refs
    else .all [.check "Tatsächlich erhobenes Verlangen ist bezeichnet" !d.operation.isEmpty,
      fact "Sonstige Voraussetzungen gerade dieses Aufhebungsverlangens sind rechtlich festgestellt" d.otherwiseLegalAndEffectiveForThisCommunity refs]
  let (joint, includesPledgee) := match d.actors with
    | .joint both => (fact "Verlangen ist dem Miteigentümer und Pfandgläubiger gemeinschaftlich zurechenbar" both refs,
        fact "Der Pfandgläubiger ist am tatsächlich erhobenen Verlangen beteiligt" both refs)
    | .pledgeeAlone => (.bottom, .top)
    | .coownerAlone => (.bottom, .bottom)
    | .unknown => (gap "Gemeinschaftliche Beteiligung am Aufhebungsverlangen" refs, gap "Verlangen gerade des Pfandgläubigers" refs)
    | .disputed => (fact "Gemeinschaftliche Beteiligung ist streitig" .disputed refs, fact "Verlangen des Pfandgläubigers ist streitig" .disputed refs)
  let obligation := .any [.all [prior, joint], .all [after, includesPledgee]]
  let findings := [emit "1258-before-sale-authority-joint-demand-required" [beforeSaleSource] s.share
      "Vor dem Eintritt der Verkaufsberechtigung ist ein gemeinschaftliches Aufhebungsverlangen des Miteigentümers und Pfandgläubigers erforderlich."
      (.all [base, prior]) (tick s.security.atTime),
    emit "1258-after-sale-authority-pledgee-may-demand-without-coowner" [afterSaleSource] s.share
      "Nach Eintritt der Verkaufsberechtigung kann der Pfandgläubiger die Aufhebung der Gemeinschaft ohne Zustimmung des Miteigentümers verlangen."
      (.all [base, after]) (tick s.security.atTime),
    emit "1258-identified-dissolution-demand-fulfils-the-pledge-specific-requirements" refs s.share
      "Das konkret erhobene Aufhebungsverlangen erfüllt die Anforderungen des maßgeblichen Zeitabschnitts."
      (.all [base, obligation, actual]) (tick d.when)]
  findings ++ match restriction with
  | none => []
  | some x =>
    let excluded := if x.pledge != s.security.key || !sameTime x.assessedAt s.security.atTime then
        gap "Vereinbarung der Miteigentümer zur Aufhebung genau dieser Gemeinschaft" [agreementSource]
      else .all [.check "Vereinbarung ist konkret bezeichnet" !x.id.isEmpty,
        fact (match x.type with
          | .permanentExclusion => "Die Miteigentümer haben das Aufhebungsverlangen für immer ausgeschlossen"
          | .temporaryExclusion => "Die Miteigentümer haben das Aufhebungsverlangen auf Zeit ausgeschlossen"
          | .noticePeriod => "Die Miteigentümer haben eine Kündigungsfrist vereinbart") x.agreedByCoownersForThisCommunity [agreementSource]]
    [emit "1258-restrictive-coowner-agreement-does-not-bind-an-authorized-pledgee" [agreementSource] x.id
      "Der verkaufsberechtigte Pfandgläubiger ist bei seinem Aufhebungsverlangen an diese Vereinbarung der Miteigentümer nicht gebunden."
      (.all [base, after, excluded]) (tick x.assessedAt)]

structure CommunityDivision where
  pledge : PledgeKey
  share : String
  coowner : String
  id : String
  occurred : Observation
  legallyDissolvedExactlyThisCommunity : Evidence := .unknown
  priorPledgeExistedImmediatelyBeforeTheDivision : Evidence := .unknown
  deriving Repr

inductive ReplacementKind where
  | tangible (object : MovablesTitle.ObjectKey)
  | receivable (identifiedClaim : String)
  | money (pool : String)
  deriving Repr

structure DivisionReplacement where
  pledge : PledgeKey
  share : String
  division : String
  object : ReplacementKind
  atTime : Observation
  legallyReplacesExactlyThisShare : Evidence := .unknown
  deriving Repr

def divisionReplacementRule (s : SharePledge) (d : CommunityDivision) (r : DivisionReplacement) : Branch String :=
  let refs := [substitutionSource]
  let object := match r.object with | .tangible o => o.thing | .receivable c => c | .money p => p
  let condition := if d.pledge != s.security.key || r.pledge != s.security.key || r.division != d.id ||
      d.share != s.share || r.share != s.share || d.coowner != s.pledgingCoowner then
      gap "Aufhebung und Surrogat für genau den geprüften verpfändeten Anteil" refs
    else .all [s.scope refs,
      .check "Dinglich zu prüfender Vorgang und der Ersatzgegenstand sind konkret bestimmt" (!d.id.isEmpty && !object.isEmpty),
      d.occurred.seen s.security.asOf "Wirksame Aufhebung der geprüften Gemeinschaft" refs,
      r.atTime.seen s.security.asOf "Konkreter Gegenstand ist als Ersatz für den Anteil vorhanden" refs,
      compareAt s.security.atTime d.occurred Moment.noLaterThan "Der Anteil ist vor Anwendung der gesetzlichen Ersetzung verpfändet" refs,
      compareAt d.occurred r.atTime Moment.noLaterThan "Ersatzgegenstand gehört zeitlich zur Aufhebung der Gemeinschaft" refs,
      (match r.object with
       | .tangible o => .check "Ersatzgegenstand ist vom ersetzten Bruchteil zu unterscheiden" (o != s.security.key.object)
       | _ => .top),
      fact "Die Gemeinschaft hinsichtlich genau dieses Anteils ist wirksam aufgehoben" d.legallyDissolvedExactlyThisCommunity refs,
      fact "Die konkrete Pfandposition besteht unmittelbar vor ihrer Ersetzung" d.priorPledgeExistedImmediatelyBeforeTheDivision refs,
      fact "Genau dieser Gegenstand tritt rechtlich an die Stelle des verpfändeten Anteils" r.legallyReplacesExactlyThisShare refs]
  emit "1258-pledge-attaches-to-the-identified-replacement-of-the-share" refs object
    "Dem Pfandgläubiger gebührt das Pfandrecht an dem konkret an die Stelle des Anteils getretenen Gegenstand. Der zugeordnete Ersatz tritt als Pfandgegenstand an die Stelle des Anteils."
    condition (tick r.atTime)

inductive CurrentSaleRight where
  | ordinary (review : ShareSaleAuthority)
  | individuallyAssessed (source : AssessedAuthority) (atTime : Observation) (stillExists : Evidence)
  | unknown | disputed
  deriving Repr

def unchangedShareSaleRule (s : SharePledge) (right : CurrentSaleRight) : Branch String :=
  let refs := [retentionSource, OrdinaryPledgeSaleAuthority.maturitySource, OrdinaryPledgeSaleAuthority.monetarySource]
  let context := match right with
    | .ordinary f => .all [s.ordinaryAuthority f refs,
        if sameTime f.security.atTime s.security.atTime then .top else
          gap "Verkaufsbefugnis für denselben Beurteilungszeitpunkt" refs]
    | .individuallyAssessed f t existsAt => .all [f.qualifies s refs,
        if sameTime t s.security.atTime then .top else gap "Verkaufsbefugnis für denselben Beurteilungszeitpunkt" refs,
        compareAt f.arose t Moment.noLaterThan "Festgestellte Verkaufsbefugnis ist am Beurteilungszeitpunkt bereits entstanden" refs,
        fact "Die konkret bezeichnete Verkaufsbefugnis besteht zu diesem Beurteilungszeitpunkt" existsAt refs]
    | .unknown => gap "Eigenständige Verkaufsbefugnis für genau diesen Anteil" refs
    | .disputed => fact "Eigenständige Verkaufsbefugnis für genau diesen Anteil ist streitig" .disputed refs
  emit "1258-authority-for-sale-of-that-share-remains-unaffected" refs s.share
    "Die eigenständig belegte Befugnis des Pfandgläubigers zum Verkauf genau dieses Anteils bleibt unberührt."
    (.all [s.scope refs, context]) (tick s.security.atTime)

namespace Examples

open PledgeEnding.Examples (date atDate)

def statutory : StatutoryPledge :=
  ⟨⟨"Werkunternehmerpfandrecht W7", ⟨"Geige W", none⟩⟩, ⟨"Geige W", .movable⟩,
    "Vergütung aus der Geigenreparatur", "Werkstatt Meret",
    atDate 2 2, atDate 3 12, date 8 25, .statutory "§ 647 BGB" .yes, .yes, .yes⟩

def adapted1252 : CorrespondingRule :=
  ⟨statutory.pledge, statutory.claim, 1252, "Akzessorisches Ende mit Erlöschen der gesicherten Vergütungsforderung",
    statutory.atTime, .yes⟩

def endedRepairs : StatutoryDebtLoss :=
  ⟨statutory.pledge, statutory.claim, atDate 4 5, .yes⟩

def coowner := "Runa"
def pledgee := "Ngoc"
def shareId := "Hälfte R"
def boat : Possession.Thing := ⟨"Boot Kranich", .movable⟩
def shareKey : PledgeKey := ⟨"Anteilspfand Boot", ⟨boat.id, some shareId⟩⟩
def securedClaim := "Darlehen D14"

def security : ShareSecurityAt :=
  ⟨shareKey, securedClaim, pledgee, atDate 2 3, atDate 4 22, date 8 25, .yes, .yes, .yes⟩

def ownership : FractionalOwnership :=
  ⟨boat, [⟨shareId, coowner, .yes⟩, ⟨"Hälfte J", "Joris", .yes⟩], (tick security.atTime).getD 0, .yes, .yes⟩

def share : SharePledge := ⟨security, ownership, coowner, shareId, .yes⟩

def administration : CommunityPower :=
  ⟨shareKey, coowner, pledgee, "Konkretes Stimmrecht zur Verwaltung des Bootes", security.atTime, .administration, .yes⟩

def demand : DissolutionDemand :=
  ⟨shareKey, coowner, pledgee, "Aufhebungsverlangen U5", security.atTime, .pledgeeAlone, .yes⟩

def restriction (kind : RestrictionKind) : PartitionRestriction :=
  ⟨shareKey, "Klausel K4 des Gemeinschaftsvertrags", kind, security.atTime, .yes⟩

def maturity : MatureClaim :=
  ⟨securedClaim, securedClaim, .part, ⟨16000, "Cent"⟩, atDate 4 11, .yes⟩

def previousAuthority : ShareSaleAuthority :=
  ⟨{security with atTime := atDate 4 12}, .originallyForMoney .yes, maturity⟩

def currentAuthority : ShareSaleAuthority := { previousAuthority with security }

def incompatibleAuthority : ShareSaleAuthority :=
  { previousAuthority with
    security := {previousAuthority.security with created := atDate 1 4, atTime := atDate 1 18}
    maturity := {maturity with dueSince := atDate 1 16} }

def alternativeAuthority : AssessedAuthority :=
  ⟨shareKey, securedClaim, pledgee, "Für diesen Vorgang separat geprüfte gesetzliche Verwertungsbefugnis", atDate 4 12, .yes⟩

def division : CommunityDivision :=
  ⟨shareKey, shareId, coowner, "Aufhebung A6", atDate 4 25, .yes, .yes⟩

def replacement : DivisionReplacement :=
  ⟨shareKey, shareId, division.id, .receivable "Konkreter Auskehranspruch G7", atDate 4 29, .yes⟩

private def branchStatus (findings : List (Branch String)) (id : String) (polarity : Bool := true) : Bool :=
  (findings.find? (·.id == id)).any (fun b => b.guard.established polarity)

private abbrev openGuard (g : Guard) : Prop := g.established = false ∧ g.established false = false

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem statutory_correspondence_and_particular_rules_have_distinct_conditions :
    let transactional : StatutoryPledge := {statutory with origin := .transactional .yes}
    let nonMovable := {statutory with thing := {statutory.thing with kind := .land} }
    let unchecked := {adapted1252 with applicableInTheAdaptedForm := .unknown}
    let foreignLoss := {endedRepairs with claim := "Anderer Werklohn"}
    let id := "1257-1252-statutory-pledge-extinguishes-with-its-claim"
    statutory.extension.established = true ∧
    transactional.extension.established false = true ∧
    nonMovable.extension.established false = true ∧
    openGuard (unchecked.applies statutory) ∧
    branchStatus (statutoryReferenceRules statutory adapted1252 (some endedRepairs)) id = true ∧
    branchStatus (statutoryReferenceRules statutory adapted1252 (some foreignLoss)) id = false ∧
    branchStatus (statutoryReferenceRules statutory adapted1252 (some foreignLoss)) id false = false := by decide

theorem only_identified_administration_and_use_powers_are_exercised_for_the_share :
    let whole := {administration with pledge := {shareKey with object := {shareKey.object with share := none}}}
    let uncertain := {share with security := {security with createdUnderTheApplicableLaw := .unknown}}
    let land := {share with ownership := {ownership with thing := {boat with kind := .land}}}
    (communityPowerRule share administration).guard.established = true ∧
    (communityPowerRule share {administration with kind := .modeOfUse}).guard.established = true ∧
    (communityPowerRule share {administration with kind := .other}).guard.established false = true ∧
    (communityPowerRule land administration).guard.established false = true ∧
    openGuard (communityPowerRule share whole).guard ∧
    openGuard (communityPowerRule uncertain administration).guard := by decide

theorem effective_demand_changes_at_verified_sale_authority :
    let id := "1258-identified-dissolution-demand-fulfils-the-pledge-specific-requirements"
    let joint := { demand with actors := .joint .yes }
    let different := { previousAuthority with security := {previousAuthority.security with claim := "Anderes Darlehen"} }
    branchStatus (dissolutionDemandRules share (.beforeAuthority .yes) joint) id = true ∧
    branchStatus (dissolutionDemandRules share (.beforeAuthority .yes) demand) id false = true ∧
    branchStatus (dissolutionDemandRules share (.afterOrdinaryAuthority previousAuthority .unknown) demand) id = true ∧
    branchStatus (dissolutionDemandRules share (.afterOrdinaryAuthority currentAuthority .unknown) demand) id = false ∧
    branchStatus (dissolutionDemandRules share (.afterOrdinaryAuthority currentAuthority .unknown) demand) id false = false ∧
    branchStatus (dissolutionDemandRules share (.afterOrdinaryAuthority different .yes) demand) id = false ∧
    branchStatus (dissolutionDemandRules share (.afterOrdinaryAuthority different .yes) demand) id false = false := by decide

theorem inconsistent_creation_dates_do_not_transfer_authority_between_snapshots :
    let rights := "1258-after-sale-authority-pledgee-may-demand-without-coowner"
    let action := "1258-identified-dissolution-demand-fulfils-the-pledge-specific-requirements"
    let solelyOld := dissolutionDemandRules share (.afterOrdinaryAuthority incompatibleAuthority .yes) demand
    let afterSame := {previousAuthority with security := {previousAuthority.security with created := atDate 3 2}}
    let incompatibleButLater := dissolutionDemandRules share (.afterOrdinaryAuthority afterSame .yes) demand
    incompatibleAuthority.guard.established = true ∧
    afterSame.guard.established = true ∧
    branchStatus solelyOld rights = false ∧ branchStatus solelyOld rights false = false ∧
    branchStatus solelyOld action = false ∧ branchStatus solelyOld action false = false ∧
    branchStatus incompatibleButLater rights = false ∧ branchStatus incompatibleButLater rights false = false ∧
    branchStatus (dissolutionDemandRules share (.afterOrdinaryAuthority previousAuthority .unknown) demand) action = true := by decide

theorem all_three_agreement_barriers_only_cease_to_bind_the_authorized_pledgee :
    let classes := [RestrictionKind.permanentExclusion, .temporaryExclusion, .noticePeriod]
    let id := "1258-restrictive-coowner-agreement-does-not-bind-an-authorized-pledgee"
    let evaluate (stage : SaleStage) (kind : RestrictionKind) :=
      branchStatus (dissolutionDemandRules share stage demand (some (restriction kind))) id
    classes.all (evaluate (.afterOrdinaryAuthority previousAuthority .unknown)) = true ∧
    classes.all (fun kind => !(evaluate (.beforeAuthority .yes) kind)) = true := by decide

theorem substitution_requires_a_legal_replacement_of_the_actual_share :
    let foreign := {replacement with division := "Andere Aufhebung"}
    let unrelated := {replacement with legallyReplacesExactlyThisShare := .no}
    let prior := {replacement with atTime := atDate 4 24}
    (divisionReplacementRule share division replacement).guard.established = true ∧
    (divisionReplacementRule share division replacement).eventAt = tick replacement.atTime ∧
    openGuard (divisionReplacementRule share division foreign).guard ∧
    (divisionReplacementRule share division unrelated).guard.established false = true ∧
    (divisionReplacementRule share division prior).guard.established false = true := by decide

theorem retaining_the_sale_right_needs_an_independent_current_basis :
    let notDue := {currentAuthority with maturity := {maturity with extent := .notDue}}
    (unchangedShareSaleRule share (.ordinary currentAuthority)).guard.established = true ∧
    (unchangedShareSaleRule share (.ordinary notDue)).guard.established false = true ∧
    openGuard (unchangedShareSaleRule share (.ordinary previousAuthority)).guard ∧
    (unchangedShareSaleRule share (.individuallyAssessed alternativeAuthority share.security.atTime .yes)).guard.established = true ∧
    openGuard (unchangedShareSaleRule share (.individuallyAssessed alternativeAuthority share.security.atTime .unknown)).guard := by decide

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"SP-" ++ id, description, findings, (date 8 25).tick?, [], []⟩

private def demandDemo (id description : String) (stage : SaleStage) (d : DissolutionDemand)
    (r : Option PartitionRestriction := none) : PackageCase :=
  demo id description (dissolutionDemandRules share stage d r)

def cases : List PackageCase := [
  demo "1257-WORKSHOP-CLAIM-EXTINGUISHED"
    "Die Werkstatt hat aufgrund der rechtlich geprüften Reparatur an der Geige das gesetzliche Pfandrecht nach § 647. Die konkret gesicherte Forderung erlischt am 5. April vollständig. Die entsprechende Anwendung von § 1252 ist für dieses Pfand geprüft."
    (statutoryReferenceRules statutory adapted1252 (some endedRepairs)),
  demo "1257-TRANSACTIONAL-ORIGIN"
    "Das bezeichnete Geigenpfand wurde bei unverändertem Sicherungsgegenstand nachweislich rechtsgeschäftlich bestellt. Eine gesetzliche Bestellung liegt hier außerhalb dieses Befunds."
    (statutoryReferenceRules {statutory with origin := .transactional .yes} adapted1252),
  demo "1257-EXTENSION-HAS-OPEN-DETAIL"
    "Das gesetzliche Pfand ist festgestellt. Ob § 1252 hier entsprechend anwendbar ist, wurde für den konkreten Fall noch nicht geprüft."
    (statutoryReferenceRules statutory {adapted1252 with applicableInTheAdaptedForm := .unknown}),
  demo "1257-WRONG-PAID-CLAIM"
    "Nur der Lohn aus einem anderen Reparaturauftrag ist vollständig erloschen. Zum Erlöschen der tatsächlich gesicherten Vergütung liegt noch keine Feststellung vor."
    (statutoryReferenceRules statutory adapted1252 (some {endedRepairs with claim := "Anderer Werklohn"})),
  demo "1258-SHARE-MANAGEMENT-USE"
    "Runas Hälfte am Boot ist rechtlich festgestellt verpfändet. Das einzelne Stimmrecht zur Verwaltung und ein Recht zur Festlegung der Benutzungsart stehen der geprüften Quote aus der Gemeinschaft zu."
    [communityPowerRule share administration,
      communityPowerRule share {administration with kind := .modeOfUse, id := "Festlegung der individuellen Bootsbenutzung"}],
  demo "1258-UNRELATED-COMMUNITY-POWER"
    "Eine Forderung auf persönliche Erstattung ist für das verpfändete Boot belegt. Das geprüfte Recht betrifft von der Verwaltung und Benutzungsart getrennte Fragen."
    [communityPowerRule share {administration with kind := .other, id := "Erstattungsanspruch"}],
  demo "1258-SHARE-CREATION-OPEN"
    "Quoten und Verwaltungsrecht sind identifiziert. Die rechtliche Entstehung des Pfandrechts an gerade diesem Anteil ist noch offen."
    [communityPowerRule {share with security := {security with createdUnderTheApplicableLaw := .unknown}} administration],
  demo "1258-LAND-FRACTION-OUTSIDE-MOVABLE-PLEDGE-TITLE"
    "Die geprüfte Position ist ein Bruchteil an einem Grundstück. Die Voraussetzungen des Titels über das Pfandrecht an beweglichen Sachen liegen für den bezeichneten Gegenstand nicht vor."
    [communityPowerRule {share with ownership := {ownership with thing := {boat with kind := .land}}} administration],
  demandDemo "1258-BEFORE-JOINT-DEMAND"
    "Vor dem belegten erstmaligen Eintritt der Verkaufsberechtigung verlangen Runa und Ngoc am 22. April die Aufhebung der Bootsgemeinschaft gemeinsam."
    (.beforeAuthority .yes) {demand with actors := .joint .yes},
  demandDemo "1258-BEFORE-PLEDGEE-ALONE"
    "Vor dem nachweislich noch ausstehenden Eintritt der Verkaufsberechtigung verlangt Ngoc am 22. April allein die Aufhebung."
    (.beforeAuthority .yes) demand,
  demandDemo "1258-AFTER-PERMANENT-EXCLUSION"
    "Der fällige Teil der gesicherten Geldforderung berechtigt Ngoc bereits am 12. April zum Verkauf. Ngoc verlangt am 22. April allein die Aufhebung. Die Miteigentümer haben sie auf Dauer ausgeschlossen."
    (.afterOrdinaryAuthority previousAuthority .unknown) demand (some (restriction .permanentExclusion)),
  demandDemo "1258-AFTER-TEMPORARY-EXCLUSION"
    "Die Verkaufsberechtigung ist belegt. Ngoc verlangt trotz des von den Miteigentümern auf Zeit vereinbarten Ausschlusses allein Aufhebung."
    (.afterOrdinaryAuthority previousAuthority .unknown) demand (some (restriction .temporaryExclusion)),
  demandDemo "1258-AFTER-NOTICE-CLAUSE"
    "Die Verkaufsberechtigung ist belegt. Ngoc verlangt allein Aufhebung. Die Miteigentümer haben hierfür eine Kündigungsfrist vereinbart."
    (.afterOrdinaryAuthority previousAuthority .unknown) demand (some (restriction .noticePeriod)),
  demandDemo "1258-AUTHORITY-SAME-TIME-OPEN"
    "Der Eintritt der geprüften Verkaufsberechtigung und das alleinige Aufhebungsverlangen sind am 22. April derselben Zeitmarke zugeordnet. Ihre Reihenfolge ist offen. Die Miteigentümer haben eine Kündigungsfrist vereinbart."
    (.afterOrdinaryAuthority currentAuthority .unknown) demand (some (restriction .noticePeriod)),
  demandDemo "1258-AUTHORITY-CREATION-DISPUTED"
    "Das konkrete Anteilspfand ist für das Aufhebungsverlangen mit Entstehungsdatum 3. Februar erfasst. Eine behauptete Verkaufsberechtigung am 18. Januar stützt sich für dasselbe Pfand auf ein hiervon abweichendes Entstehungsdatum."
    (.afterOrdinaryAuthority incompatibleAuthority .yes) demand,
  demo "1258-PLEDGE-CONTINUES-ON-REPLACEMENT"
    "Die Gemeinschaft hinsichtlich Runas Hälfte wird am 25. April wirksam aufgehoben. Am 29. April steht ein rechtlich identifizierter Auskehranspruch fest, der an die Stelle genau dieses Anteils tritt. Das Pfandrecht am Anteil bestand unmittelbar vor der Ersetzung."
    [divisionReplacementRule share division replacement],
  demo "1258-REPLACEMENT-NEGATIVE"
    "Ein gesonderter Auskehranspruch ist rechtlich bestimmt. Dieser Anspruch tritt nach der Prüfung gerade nicht an die Stelle der verpfändeten Bootshälfte."
    [divisionReplacementRule share division {replacement with legallyReplacesExactlyThisShare := .no}],
  demo "1258-REPLACEMENT-FOREIGN-DIVISION"
    "Auskehranspruch und Gemeinschaftsauflösung sind in verschiedenen Vorgängen dokumentiert. Die Zuordnung zum selben Anteil und Aufhebungsvorgang ist offen."
    [divisionReplacementRule share division {replacement with division := "Aufhebung A7"}],
  demo "1258-SALE-OF-SHARE-UNAFFECTED"
    "Am 22. April steht für dieselbe verpfändete Bootshälfte ein fälliger gesicherter Geldanteil fest. Die hierdurch selbständig belegte Verkaufsbefugnis wird neben der Aufhebung geprüft."
    [unchangedShareSaleRule share (.ordinary currentAuthority)],
  demo "1258-SALE-NOT-DUE"
    "Die gesicherte Geldforderung ist für die ordentliche Verkaufsbefugnis zum Prüfzeitpunkt nachweislich noch nicht fällig."
    [unchangedShareSaleRule share (.ordinary {currentAuthority with maturity := {maturity with extent := .notDue}})],
  demo "1258-CURRENT-SALE-UNVERIFIED"
    "Für den 12. April ist eine Verkaufsbefugnis belegt. Ein entsprechend zugeordneter Befund für den 22. April liegt noch nicht vor."
    [unchangedShareSaleRule share (.ordinary previousAuthority)]]

end Examples

def package : Package := ⟨"statutory-and-shared-pledges", "Gesetzliches Pfandrecht und Pfand am Miteigentumsanteil §§ 1257–1258 BGB", Examples.cases⟩

end GermanLegalLean.BGB.StatutoryAndSharedPledges
