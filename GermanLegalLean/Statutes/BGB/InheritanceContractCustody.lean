import GermanLegalLean.Statutes.BGB.InheritanceContractChallenge
import GermanLegalLean.Statutes.BGB.TestamentDelivery
import GermanLegalLean.Statutes.BGB.TestamentCustodyAndReturn

namespace GermanLegalLean.BGB.InheritanceContractCustody

open InheritanceContractDispositions (ReviewedContract)
open InheritanceContractFormation (Party Participation)
open JointTestamentForms (Originator)
open PerformanceBreach (Occurrence)
open TestamentDelivery
open TestamentCustodyAndReturn (ReturnNotice)

abbrev deliverySource := "bgb.2300.1.1.corresponding-delivery-of-the-inheritance-contract"
abbrev openingSource := "bgb.2300.1.1.corresponding-nullity-of-a-prohibition-on-prompt-opening"
abbrev eligibleSource := "bgb.2300.2.1.withdrawal-available-from-official-or-notarial-custody-only-for-death-dispositions"
abbrev jointSource := "bgb.2300.2.2.return-only-to-all-original-contracting-parties-jointly"
abbrev lifeSource := "bgb.2300.2.2.the-original-parties-must-live-and-testators-must-act-personally"
abbrev effectSource := "bgb.2300.2.3.a-qualified-return-triggers-the-revocation-fiction"
abbrev noticeSource := "bgb.2300.2.3.corresponding-duty-to-explain-and-document-the-consequence"

private def fact (source label : String) (e : Evidence) : Guard := .fact label e [source]
private def gap (source label : String) : Guard := fact source label .unknown
private def emit (id subject outcome source : String) (guard : Guard) (time : Option Tick := none) : Branch String :=
  ⟨id,[source],subject,outcome,guard,if guard.established then time else none⟩

structure Instrument where
  agreement : ReviewedContract
  original : String
  exactInheritanceContractDocument : Evidence := .unknown
  deriving Repr

def Instrument.bound (i : Instrument) (source : String) : Guard :=
  let c := i.agreement.document
  .all [
    .check "Die konkrete Vertragsurkunde, die Urschrift, beide Vertragsparteien und die Fallakte sind bezeichnet"
      (!c.id.isEmpty && !c.caseId.isEmpty && !i.original.isEmpty && !c.first.person.isEmpty &&
        !c.second.person.isEmpty && c.first.person != c.second.person),
    fact source "Die gepinnte Gesetzesfassung gilt für die hier untersuchte Tatsache und Rechtsfolge" c.appliesInThisEdition,
    fact source "Die betrachtete Urschrift ist genau die konkret bezeichnete Erbvertragsurkunde"
      i.exactInheritanceContractDocument]

structure OpeningFile where
  instrument : Instrument
  side : Originator
  dossier : Dossier
  deriving Repr

def OpeningFile.bound (f : OpeningFile) (source : String) : Guard :=
  let c := f.instrument.agreement.document
  let actor := f.instrument.agreement.party f.side
  .all [f.instrument.bound source,f.dossier.documentBound source,actor.testatorRole source,
    .check "Der ausgewählte Erblasser und die Urschrift stimmen mit der konkreten Erbvertragsakte überein"
      (f.dossier.document == f.instrument.original && f.dossier.will.id == c.id &&
        f.dossier.will.testator == actor.person && f.dossier.will.review.caseId == c.caseId &&
        f.dossier.will.review.asOf == c.asOf),
    match f.dossier.will.executed.time with
    | some stamp => .all [
        .check "Der mögliche Errichtungszeitpunkt ist dem konkreten Erbvertrag zugeordnet" (stamp == c.concluded.atTime),
        fact source "Die angegebene Erbvertragsabgabe ist in der Ablieferungsakte belegt" f.dossier.will.executed.occurred]
    | none => .top]

def OpeningFile.deathDistinctFromFormation (f : OpeningFile) (d : DeathReport) : Guard :=
  let c := f.instrument.agreement.document
  if d.person == f.dossier.will.testator && d.death.name == c.concluded.name &&
      d.death.established == .yes && c.concluded.established == .yes && d.death.atTime ≤ c.asOf then
    fact deliverySource "Vertragsschluss und konkret zugeordneter Tod tragen dieselbe Ereigniskennung" .disputed
  else .top

def OpeningFile.deliveryDuty (f : OpeningFile) (h : HoldingAtDeathNotice) (d : DeathReport) : Guard :=
  .all [f.bound deliverySource,f.deathDistinctFromFormation d,h.duty f.dossier d]

def OpeningFile.authorityDuty (f : OpeningFile) (s : OfficialStorage) (d : DeathReport) : Guard :=
  .all [f.bound deliverySource,f.deathDistinctFromFormation d,s.duty f.dossier d]

def OpeningFile.courtDuty (f : OpeningFile) (s : OfficialStorage) (d : DeathReport) (k : CourtKnowledge) : Guard :=
  .all [f.bound deliverySource,f.deathDistinctFromFormation d,k.mustArrange f.dossier s d]

def OpeningFile.openingProhibitionVoid (f : OpeningFile) (r : OpeningRestriction) : Guard :=
  .all [f.bound openingSource,r.void f.dossier]

inductive Custodian where
  | officially (legallyOfficialCustody : Evidence)
  | notarially (legallyNotarialCustody : Evidence)
  | privately | unknown | disputed
  deriving Repr

def Custodian.eligible (s : Custodian) : Guard :=
  match s with
  | .officially proved => fact eligibleSource "Die bezeichnete Stelle verwahrt diese Urschrift amtlich" proved
  | .notarially proved => fact eligibleSource "Die bezeichnete Notarstelle verwahrt diese Urschrift rechtlich in notarieller Verwahrung" proved
  | .privately => .bottom
  | .unknown => gap eligibleSource "Die Art der Verwahrung ist konkret bestimmt"
  | .disputed => fact eligibleSource "Die Art der Verwahrung ist für die bezeichnete Urschrift streitig" .disputed

structure Custody where
  instrument : Instrument
  authority : String
  kind : Custodian
  admission : Occurrence
  admittedThisOriginal : Evidence := .unknown
  deriving Repr

def Custody.identified (s : Custody) : Guard :=
  let c := s.instrument.agreement.document
  .all [s.instrument.bound eligibleSource,
    .check "Verwahrstelle und Beginn der Verwahrung sind als konkrete Identitäten bezeichnet"
      (!s.authority.isEmpty && !s.admission.name.isEmpty),
    s.admission.observed c.asOf "Aufnahme gerade dieser Urschrift in diese Verwahrung" [eligibleSource],
    if (s.admission.atTime < c.concluded.atTime || s.admission.name == c.concluded.name) &&
        s.admission.established == .yes && c.concluded.established == .yes && s.admittedThisOriginal == .yes then
      fact eligibleSource "Aufnahme und Errichtung widersprechen einander in der Reihenfolge oder in der Ereigniskennung" .disputed
    else .top,
    fact eligibleSource "Beginn, Stelle und Gegenstand der Verwahrung gehören zu der exakt bezeichneten Urschrift"
      s.admittedThisOriginal]

def Custody.notarial (s : Custody) (source : String) : Guard :=
  match s.kind with
  | .notarially proved => fact source "Diese Urkunde befand sich beim bezeichneten Notar in notarieller Verwahrung" proved
  | .officially _ | .privately => .bottom
  | .unknown => gap source "Die Verwahrung durch diese Notarstelle ist belegt"
  | .disputed => fact source "Notarielle Verwahrung der Urschrift ist streitig" .disputed

structure NotarialPossession where
  storage : Custody
  deathEvent : String
  liableAt : Tick
  remainedInThatNotarysCustodyWhenDutyArises : Evidence := .unknown
  deriving Repr

def OpeningFile.notaryDeliveryDuty (f : OpeningFile) (n : NotarialPossession) (d : DeathReport) : Guard :=
  let s := n.storage
  let filed := f.instrument.agreement.document
  let stored := s.instrument.agreement.document
  .all [f.bound deliverySource,f.deathDistinctFromFormation d,f.dossier.deliveryScope deliverySource,d.bound f.dossier deliverySource,
    s.identified,s.notarial deliverySource,
    .check "Die notarielle Verwahrung betrifft dieselbe Urschrift und denselben Erbvertrag"
      (s.instrument.original == f.instrument.original && stored.id == filed.id && stored.caseId == filed.caseId &&
        stored.asOf == filed.asOf && stored.first.person == filed.first.person && stored.second.person == filed.second.person &&
        stored.concluded.atTime == filed.concluded.atTime && n.deathEvent == d.death.name &&
        n.liableAt == max d.death.atTime s.admission.atTime),
    if s.admission.name == d.death.name && s.admission.established == .yes && d.death.established == .yes then
      fact deliverySource "Belegte Aufnahme der Urschrift und Tod tragen widersprüchlich dieselbe Ereigniskennung" .disputed
    else .top,
    fact deliverySource "Die Urschrift befindet sich bei Entstehung der Ablieferungspflicht noch beim konkret bezeichneten Notar"
      n.remainedInThatNotarysCustodyWhenDutyArises]

def OpeningFile.findings (f : OpeningFile) (d : DeathReport) (h : Option HoldingAtDeathNotice)
    (s : Option OfficialStorage) (k : Option CourtKnowledge) (n : Option NotarialPossession)
    (r : Option OpeningRestriction) : List (Branch String) :=
  let subject := f.instrument.original ++ " · " ++ d.person
  [emit "2300-possessor-must-deliver-the-specific-inheritance-contract-promptly" subject
     "Der bezeichnete Besitzer muss die Urschrift nach Kenntnis dieses Todesfalls unverzüglich beim zuständigen Nachlassgericht abliefern."
     deliverySource (h.elim (gap deliverySource "Die konkrete Besitz- und Kenntnisakte ist festgestellt") (f.deliveryDuty · d))
     (h.map (·.start)),
   emit "2300-noncourt-authority-must-deliver-the-stored-inheritance-contract" subject
     "Die bezeichnete Behörde muss den amtlich verwahrten Erbvertrag nach dem belegten Erbfall dem Nachlassgericht abliefern."
     deliverySource (s.elim (gap deliverySource "Die Zuständigkeit der amtlich verwahrenden Behörde ist bestimmt") (f.authorityDuty · d))
     (s.map (fun storage => max d.death.atTime storage.enteredCustody.atTime)),
   emit "2300-probate-court-must-arrange-delivery-of-the-stored-inheritance-contract" subject
     "Das zuständige Nachlassgericht muss nach seiner belegten Kenntnis die Ablieferung der bezeichneten Urschrift bei der Behörde veranlassen."
     deliverySource (match s,k with
       | some storage,some knowledge => f.courtDuty storage d knowledge
       | _,_ => gap deliverySource "Behördliche Verwahrung und Kenntniserlangung des Nachlassgerichts sind zugeordnet")
     (s.bind (fun storage => k.map (fun knowledge => max (max d.death.atTime storage.enteredCustody.atTime) knowledge.learned.atTime))),
   emit "2300-notary-must-submit-the-inheritance-contract-to-the-probate-court" subject
     "Der verwahrende Notar muss die Urschrift nach Eintritt des Erbfalls gemäß § 34a Absatz 3 Satz 1 BeurkG beim Nachlassgericht abliefern; sie verbleibt danach dort."
     deliverySource (n.elim (gap deliverySource "Die konkrete notarielle Verwahrung nach § 34a Absatz 3 BeurkG ist festgestellt")
       (f.notaryDeliveryDuty · d))
     (n.map (·.liableAt)),
   emit "2300-specific-prohibition-on-prompt-opening-of-the-inheritance-contract-is-void"
     (f.instrument.original ++ (r.elim "" (fun order => " · " ++ order.order)))
     "Die konkret bezeichnete Anordnung gegen die alsbaldige Eröffnung der Erbvertragsurkunde nach dem Tod ist nichtig."
     openingSource (r.elim (gap openingSource "Die Anordnung eines Erblassers zur alsbaldigen Eröffnung ist festgestellt")
       f.openingProhibitionVoid) f.dossier.will.executed.time]

inductive Contents where
  | deathDispositionsOnly (completeLegalInventory : Evidence)
  | containsInterVivosClause (clause : String) (identifiedAdditionalContractualContent : Evidence)
  | unknown | disputed
  deriving Repr

def Contents.qualified (v : Contents) : Guard :=
  match v with
  | .deathDispositionsOnly proved =>
    fact eligibleSource "Das vollständige Urkundeninventar enthält ausschließlich Verfügungen von Todes wegen" proved
  | .containsInterVivosClause clause proved =>
    if clause.isEmpty || proved == .no then
      gap eligibleSource "Ein ausgeschlossenes oder nicht bezeichnetes Zusatzgeschäft ersetzt kein vollständiges Urkundeninventar"
    else .deny (fact eligibleSource "Die Urkunde enthält die bezeichnete zusätzliche rechtsgeschäftliche Regelung unter Lebenden" proved)
  | .unknown => gap eligibleSource "Ob die Urkunde ausschließlich Verfügungen von Todes wegen enthält, ist geklärt"
  | .disputed => fact eligibleSource "Das urkundenscharfe Inventar von Todes wegen und lebzeitigem Inhalt ist streitig" .disputed

structure LifeAtReturn where
  person : String
  assessmentAt : Tick
  aliveWhenAssessed : Evidence := .unknown
  death : Option Occurrence := none
  deriving Repr

def LifeAtReturn.alive (l : LifeAtReturn) (p : Party) (s : Custody) (reference : Tick) (returnId : String) : Guard :=
  let c := s.instrument.agreement.document
  if l.person != p.person || reference != l.assessmentAt then
    gap lifeSource "Der Lebensstatus ist der richtigen ursprünglichen Vertragspartei und genau dem Rücknahmezeitpunkt zugeordnet"
  else
    let stated := fact lifeSource "Die konkrete ursprüngliche Vertragspartei lebt zum betrachteten Zeitpunkt" l.aliveWhenAssessed
    match l.death with
    | none => stated
    | some d =>
      if d.established == .disputed && d.atTime ≤ c.asOf then
        fact lifeSource "Der zeitlich beanspruchte Tod dieser Vertragspartei ist streitig" .disputed
      else if d.established != .yes || d.atTime > c.asOf || d.name.isEmpty then stated
      else if d.name == s.admission.name || d.name == c.concluded.name || d.name == returnId ||
          (d.atTime < c.concluded.atTime && c.concluded.established == .yes) ||
          (d.atTime < reference && l.aliveWhenAssessed == .yes) ||
          (d.atTime > reference && l.aliveWhenAssessed == .no) then
        fact lifeSource "Lebensstatus, Todesbescheinigung oder Kennung widersprechen einem konkret zugeordneten Ereignis" .disputed
      else if d.atTime == reference then
        gap lifeSource "Reihenfolge von Rücknahme und Tod innerhalb derselben Zeitmarke ist bestimmt"
      else if l.aliveWhenAssessed == .disputed then stated
      else .check "Der belegte Tod der Vertragspartei liegt nach dem Rücknahmezeitpunkt" (reference < d.atTime)

structure Eligibility where
  custody : Custody
  contents : Contents
  firstLife : LifeAtReturn
  secondLife : LifeAtReturn
  assessmentAt : Tick
  stillInThisCustody : Evidence := .unknown
  deriving Repr

def Eligibility.custodyAtReview (e : Eligibility) : Guard :=
  let c := e.custody.instrument.agreement.document
  .all [e.custody.identified,
    .check "Die bezeichnete Zeit liegt innerhalb der zugrunde gelegten Verwahrungsakte"
      (e.custody.admission.atTime ≤ e.assessmentAt && e.assessmentAt ≤ c.asOf),
    fact eligibleSource "Die genau bezeichnete Verwahrung der einen Urschrift bestand unmittelbar bis zum geprüften Zeitpunkt"
      e.stillInThisCustody]

def Eligibility.bothLive (e : Eligibility) (event : String) : Guard :=
  let c := e.custody.instrument.agreement.document
  let first := e.firstLife.alive c.first e.custody e.assessmentAt event
  let second := e.secondLife.alive c.second e.custody e.assessmentAt event
  match e.firstLife.death,e.secondLife.death with
  | some a,some b =>
    if e.firstLife.person == c.first.person && e.secondLife.person == c.second.person &&
        !a.name.isEmpty && a.name == b.name && a.established == .yes && b.established == .yes &&
        a.atTime ≤ c.asOf && b.atTime ≤ c.asOf then
      fact lifeSource "Die festgestellten Todesfälle beider ursprünglicher Parteien teilen eine Ereigniskennung" .disputed
    else .all [first,second]
  | _,_ => .all [first,second]

def Eligibility.mayBeReturned (e : Eligibility) (event : String := "") : Guard :=
  .all [e.custodyAtReview,e.custody.kind.eligible,e.custody.instrument.agreement.qualifies eligibleSource,
    e.contents.qualified,e.bothLive event]

structure ParticipationAtReturn where
  party : String
  event : String
  appearance : Participation
  participatesInThisRelease : Evidence := .unknown
  legallyCapableToMakeThisReturnDecision : Evidence := .unknown
  deriving Repr

def ParticipationAtReturn.takesPart (r : ParticipationAtReturn) (p : Party) (event : Occurrence) : Guard :=
  .all [.check "Entgegennahme gehört zu genau dieser Vertragsseite und dieser gemeinsamen Übergabe"
    (r.party == p.person && r.event == event.name),
    fact jointSource "Die bezeichnete Vertragsseite hat an genau dieser Rückgabe teilgenommen" r.participatesInThisRelease]

def ParticipationAtReturn.legallyReceived (r : ParticipationAtReturn) (p : Party) (event : Occurrence) : Guard :=
  let appearance := match p.role with
  | .testator => r.appearance.forSide p.person lifeSource false
  | .counterpartyOnly => r.appearance.forSide p.person lifeSource true
  | .unknown => gap lifeSource "Die rechtliche Erblasserrolle für die persönliche Teilnahme ist bestimmt"
  | .disputed => fact lifeSource "Die rechtliche Erblasserrolle der ursprünglichen Partei ist streitig" .disputed
  .all [r.takesPart p event,appearance,
    fact lifeSource "Die Rolle dieser ursprünglichen Vertragspartei in dieser Urkunde ist belegt" p.actualContractRoleEstablished,
    fact lifeSource "Die jeweils handelnde Person kann die konkrete Entscheidung zur Rücknahme rechtswirksam treffen"
      r.legallyCapableToMakeThisReturnDecision]

structure JointReturn where
  eligibility : Eligibility
  custodian : String
  original : String
  released : Occurrence
  first : ParticipationAtReturn
  second : ParticipationAtReturn
  reachedPartiesInOneCompletedRelease : Evidence := .unknown
  deriving Repr

def JointReturn.identified (r : JointReturn) : Guard :=
  let s := r.eligibility.custody
  let c := s.instrument.agreement.document
  .all [s.identified,
    .check "Tatsächliche Aushändigung betrifft genau diese verwahrte Urschrift und dieselbe verwahrende Stelle"
      (r.original == s.instrument.original && r.custodian == s.authority && !r.released.name.isEmpty),
    r.released.observed c.asOf "Aus der konkret bezeichneten Verwahrung wurde die Urschrift tatsächlich ausgehändigt" [jointSource],
    if (r.released.name == s.admission.name && s.admission.established == .yes ||
        r.released.name == c.concluded.name && c.concluded.established == .yes ||
        r.released.atTime < s.admission.atTime && s.admission.established == .yes) &&
        r.released.established == .yes then
      fact jointSource "Belegte Aushändigung widerspricht der früheren Aufnahme oder der Kennung eines anderen Vorgangs" .disputed
    else .top]

def JointReturn.bothParticipate (r : JointReturn) : Guard :=
  let c := r.eligibility.custody.instrument.agreement.document
  .all [r.identified,r.first.takesPart c.first r.released,r.second.takesPart c.second r.released,
    fact jointSource "Beide Empfangsbelege beziehen sich auf dieselbe einzige vollzogene Übergabe an die Vertragsparteien"
      r.reachedPartiesInOneCompletedRelease]

def JointReturn.bothLegallyParticipate (r : JointReturn) : Guard :=
  let c := r.eligibility.custody.instrument.agreement.document
  .all [r.bothParticipate,r.first.legallyReceived c.first r.released,r.second.legallyReceived c.second r.released]

def JointReturn.qualified (r : JointReturn) : Guard :=
  let physical := r.identified
  if physical.gaps.any (·.evidence == .disputed) then physical
  else .all [r.bothLegallyParticipate,
    .check "Befugnis und tatsächliche Handlung beziehen sich auf dieselbe Rücknahmezeit" (r.released.atTime == r.eligibility.assessmentAt),
    r.eligibility.mayBeReturned r.released.name]

def JointReturn.deemedRevocation (r : JointReturn) : Guard := r.qualified

def JointReturn.noticeDocumented (r : JointReturn) (n : ReturnNotice) : Guard :=
  .all [r.qualified,
    .check "Belehrung, Urschrift und Aktenvermerk sind derselben tatsächlich gemeinsamen Rückgabe zugeordnet"
      (n.authority == r.custodian && n.original == r.original && n.event == r.released.name),
    fact noticeSource "Die zurückgebende Stelle hat die beteiligten Vertragsseiten über die konkrete Widerrufsfolge belehrt"
      n.legalEffectWasExplained,
    fact noticeSource "Die Belehrung ist auf der zurückgegebenen Urschrift vermerkt" n.noticeWasMarkedOnTheOriginal,
    fact noticeSource "Belehrung und Vermerk sind aktenkundig gemacht" n.bothActionsWereEnteredInTheFile]

def JointReturn.notaryRegistryDuty (r : JointReturn) : Guard :=
  .all [r.qualified,r.eligibility.custody.notarial noticeSource]

def Eligibility.finding (e : Eligibility) : Branch String :=
  emit "2300-eligible-inheritance-contract-may-be-withdrawn-from-custody" e.custody.instrument.original
    "Die bezeichnete Erbvertragsurkunde kommt zum geprüften Zeitpunkt für die Rücknahme aus der amtlichen oder notariellen Verwahrung in Betracht."
    eligibleSource (e.mayBeReturned) (some e.assessmentAt)

def JointReturn.findings (r : JointReturn) (n : Option ReturnNotice := none) : List (Branch String) :=
  let subject := r.original
  let t := some r.released.atTime
  [r.eligibility.finding,
   emit "2300-a-single-physical-return-includes-all-original-parties" subject
     "Die bezeichnete Urschrift wurde in einer einzigen gemeinsamen Aushändigung an beide ursprünglichen Vertragsseiten übergeben."
     jointSource r.bothParticipate t,
   emit "2300-joint-return-to-both-living-original-parties-satisfies-personal-participation" subject
     "Beide ursprünglichen Vertragsparteien leben und nehmen an der gemeinsamen Übergabe in der rechtlich nötigen Weise teil."
     lifeSource (.all [r.bothLegallyParticipate,r.eligibility.bothLive r.released.name,
       .check "Lebensstatus und Teilnahme sind derselben Rückgabezeit zugeordnet" (r.released.atTime == r.eligibility.assessmentAt)]) t,
   emit "2300-qualified-joint-return-of-the-original-deems-the-inheritance-contract-revoked" subject
     "Die verifizierten Voraussetzungen der tatsächlich gemeinsamen Rücknahme führen zur Widerrufsfiktion für die zurückgenommene Erbvertragsurkunde."
     effectSource r.deemedRevocation t,
   emit "2300-authority-should-explain-annotate-and-record-the-consequence-of-the-joint-return" subject
     "Die zurückgebende Stelle soll über die Widerrufsfolge belehren, dies auf der Urschrift vermerken und beide Schritte aktenkundig machen."
     noticeSource r.qualified t,
   emit "2300-notice-annotation-and-recording-are-established-for-the-joint-return" subject
     "Belehrung, Vermerk auf der Urschrift und Aktenkundigkeit sind für denselben Rückgabevorgang belegt."
     noticeSource (n.elim (.all [r.qualified,gap noticeSource "Die drei Schritte sind dieser konkreten Rückgabe zugeordnet"])
       r.noticeDocumented) t,
   emit "2300-notary-must-notify-the-register-authority-of-a-qualified-return" subject
     "Die zurückgebende Notarstelle muss die Rückgabe nach § 34a Absatz 2 BeurkG der Registerbehörde mitteilen."
     noticeSource r.notaryRegistryDuty t]

namespace Examples

open InheritanceAcceptance (Observed)
open InheritanceContractChallenge.Examples (syntheticAttempt)

private def a := (syntheticAttempt 185 230 231 990).matter.agreement
private def c := a.document
private def instrument : Instrument := ⟨a,"Erbvertragsurschrift N19",.yes⟩
private def file : OpeningFile := ⟨instrument,.first,
  ⟨⟨⟨c.caseId,"Ablieferung im Erbvertragsverfahren",c.asOf,.yes⟩,c.id,c.first.person,Observed.at c.concluded.atTime⟩,
    instrument.original,"Nachlassgericht Uchten",.yes,.yes⟩⟩
private def death : DeathReport := ⟨c.first.person,⟨"Belegter maßgeblicher Todesfall D8",770,.yes⟩,.yes⟩
private def holder : HoldingAtDeathNotice := ⟨"Privater Besitzer P6",c.id,instrument.original,
  ⟨"Todesnachricht A5",800,.yes⟩,⟨"Tatsächliche Besitzergreifung J3",730,.yes⟩,.yes,.yes,.no⟩
private def agency : OfficialStorage := ⟨"Landesarchiv Uchten",.administrativeAuthority .yes,
  c.id,instrument.original,⟨"Verwahrungsaufnahme Archiv N3",450,.yes⟩,.yes⟩
private def courtKnows : CourtKnowledge := ⟨file.dossier.probateCourt,c.id,instrument.original,
  ⟨"Erbvertragskenntnis des Gerichts",810,.yes⟩,.yes⟩
private def prohibition : OpeningRestriction := ⟨c.id,c.first.person,"Klausel über Eröffnung V7",.yes,.neverOpen .yes⟩
private def storage : Custody := ⟨instrument,"Amtliche Verwahrstelle Uchten",.officially .yes,
  ⟨"Amtliche Aufnahme H2",420,.yes⟩,.yes⟩
private def heldByNotary : Custody := {storage with authority := "Notarin Platz", kind := .notarially .yes}
private def notaryPossession : NotarialPossession := ⟨heldByNotary,death.death.name,death.death.atTime,.yes⟩
private def time : Tick := 690
private def eligibility : Eligibility := ⟨storage,.deathDispositionsOnly .yes,
  ⟨c.first.person,time,.yes,none⟩,⟨c.second.person,time,.yes,none⟩,time,.yes⟩
private def review : JointReturn := ⟨eligibility,storage.authority,instrument.original,⟨"Gemeinsame Rückgabe G6",time,.yes⟩,
  ⟨c.first.person,"Gemeinsame Rückgabe G6",.personally c.first.person .yes,.yes,.yes⟩,
  ⟨c.second.person,"Gemeinsame Rückgabe G6",.personally c.second.person .yes,.yes,.yes⟩,.yes⟩
private def notarialReturn : JointReturn := {review with eligibility.custody := heldByNotary,custodian := heldByNotary.authority}
private def notice : ReturnNotice := ⟨heldByNotary.authority,instrument.original,review.released.name,.yes,.yes,.yes⟩
private def proxy : JointReturn := {review with first.appearance := .represented "Ermächtigte Dritte" .yes}
private def earlierDeath : JointReturn := {review with eligibility.firstLife :=
  ⟨c.first.person,time,.no,some ⟨"Belegter früherer Tod",640,.yes⟩⟩}
private def lifeDispute : JointReturn := {earlierDeath with eligibility.firstLife.aliveWhenAssessed := .yes}
private def mixed : JointReturn := {
  review with eligibility.contents := .containsInterVivosClause "Lebzeitiger Grundstücksübertragungsvertrag" .yes }
private def eventDispute : JointReturn := {review with eligibility.custody.admission.name := review.released.name}
private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

set_option maxRecDepth 20000
set_option maxHeartbeats 47000000

theorem delivery_and_opening_apply_to_the_exact_contractual_death_file_without_assuming_valid_formation :
    let nominalContract := ReviewedContract.legallyAssessed c .no
    let disputedFormation := {file with instrument.agreement := nominalContract}
    (disputedFormation.deliveryDuty holder death).established &&
    (disputedFormation.authorityDuty agency death).established &&
    (disputedFormation.courtDuty agency death courtKnows).established &&
    (disputedFormation.notaryDeliveryDuty {notaryPossession with storage.instrument.agreement := nominalContract} death).established &&
    (file.notaryDeliveryDuty {notaryPossession with remainedInThatNotarysCustodyWhenDutyArises := .no} death).established false &&
    openGuard (file.notaryDeliveryDuty {notaryPossession with remainedInThatNotarysCustodyWhenDutyArises := .unknown} death) &&
    disputed (file.deliveryDuty holder {death with death.name := c.concluded.name}) &&
    disputed (file.authorityDuty agency {death with death.name := c.concluded.name}) &&
    disputed (file.courtDuty agency {death with death.name := c.concluded.name} courtKnows) &&
    disputed (file.notaryDeliveryDuty {notaryPossession with deathEvent := c.concluded.name} {death with death.name := c.concluded.name}) &&
    (disputedFormation.openingProhibitionVoid prohibition).established &&
    ({disputedFormation with dossier.document := "Andere Urschrift"}.deliveryDuty holder death).established false &&
    (disputedFormation.openingProhibitionVoid {prohibition with instruction := .allowsPromptOpening .yes}).established false := by decide

theorem both_original_parties_and_actual_storage_contents_are_required_for_the_revocation_fiction :
    eligibility.mayBeReturned.established &&
    review.deemedRevocation.established && notarialReturn.deemedRevocation.established &&
    mixed.bothParticipate.established && mixed.deemedRevocation.established false &&
    proxy.bothParticipate.established && proxy.deemedRevocation.established false &&
    earlierDeath.deemedRevocation.established false &&
    openGuard lifeDispute.deemedRevocation && disputed lifeDispute.deemedRevocation &&
    openGuard eventDispute.deemedRevocation && disputed eventDispute.deemedRevocation &&
    disputed ({review with eligibility.custody.admission.name := c.concluded.name}.deemedRevocation) &&
    openGuard ({review with eligibility.contents := .unknown}.deemedRevocation) &&
    openGuard ({review with eligibility.contents := .containsInterVivosClause "Unbelegte andere Verfügung" .no}.deemedRevocation) &&
    ({review with second.event := "Getrennte Übergabe"}.deemedRevocation).established false := by decide

theorem notice_and_notarial_notification_are_separate_from_the_legal_effect :
    notarialReturn.deemedRevocation.established && notarialReturn.notaryRegistryDuty.established &&
    review.notaryRegistryDuty.established false &&
    (notarialReturn.noticeDocumented notice).established &&
    (notarialReturn.noticeDocumented {notice with legalEffectWasExplained := .no}).established false &&
    (notarialReturn.noticeDocumented {notice with event := "Unzugehörige Belehrung"}).established false &&
    openGuard (notarialReturn.noticeDocumented {notice with noticeWasMarkedOnTheOriginal := .unknown}) := by decide

private def row (id description : String) (results : List (Branch String)) : PackageCase :=
  ⟨"ICCUS-" ++ id,description,results,some c.asOf,[],
   ["Gegenstand ist die genau bezeichnete Urschrift. Tatsächliche Übergabe und die sie betreffenden Rechtsfolgen werden getrennt geprüft."]⟩

def cases : List PackageCase := [
  row "PRIVATE-POSSESSOR" "Der private Besitzer der bezeichneten Erbvertragsurschrift erfährt vom festgestellten Tod des Erblassers."
    (file.findings death (some holder) none none none none),
  row "OFFICIAL-CUSTODIAN" "Das zuständige Nachlassgericht erfährt nach dem Erbfall von der bei einer anderen Behörde amtlich verwahrten Urschrift."
    (file.findings death none (some agency) (some courtKnows) none none),
  row "NOTARIAL-CUSTODIAN" "Nach dem festgestellten Erbfall liegt der Erbvertrag bei der in der Akte bezeichneten Verwahrnotarin."
    (file.findings death none none none (some notaryPossession) none),
  row "OPENING-PROHIBITION" "Eine genau bezeichnete Anordnung verbietet die alsbaldige Eröffnung der Erbvertragsurkunde nach dem Tod."
    (file.findings death none none none none (some prohibition)),
  row "OTHER-ORIGINAL" "Die Ablieferungsakte enthält eine andere Urschrift als die bezeichnete Erbvertragsurkunde."
    (file.findings death (some {holder with document := "Andere Urkunde"}) none none none none),
  row "AVAILABLE-BEFORE-RETURN" "Die Voraussetzungen einer gemeinsamen Rücknahme sind belegt, eine tatsächliche Aushändigung steht erst an."
    [eligibility.finding],
  row "OFFICIAL-JOINT-RETURN" "Beide lebenden ursprünglichen Vertragsparteien nehmen dieselbe amtlich verwahrte Urschrift gemeinsam zurück."
    review.findings,
  row "NOTARIAL-JOINT-RETURN" "Die Notarstelle vollzieht die gemeinsame Rückgabe der nur letztwillige Anordnungen enthaltenden Urschrift."
    (notarialReturn.findings (some notice)),
  row "MIXED-DEED" "Dieselbe physisch zurückgegebene Erbvertragsurkunde enthält zugleich einen lebzeitigen Übertragungsvertrag."
    mixed.findings,
  row "AFTER-ORIGINAL-PARTY-DIED" "Eine ursprüngliche Partei ist nachweislich vor dem Rücknahmezeitpunkt gestorben."
    earlierDeath.findings,
  row "TESTATOR-REPRESENTED" "Die Erblasserseite bleibt der gemeinsamen Aushändigung fern und wird durch eine bevollmächtigte andere Person vertreten."
    proxy.findings,
  row "SEPARATE-RELEASE" "Die zweite ursprüngliche Partei ist nur mit einer anderen Übergabe als dem behaupteten gemeinsamen Vorgang verbunden."
    ({review with second.event := "Getrennte Übergabe"}.findings),
  row "UNKNOWN-INVENTORY" "Die tatsächliche Aushändigung ist festgestellt, der genaue rechtsgeschäftliche Gesamtinhalt der Urkunde ist offen."
    ({review with eligibility.contents := .unknown}.findings),
  row "INCONSISTENT-LIFE-EVIDENCE" "Für dieselbe ursprüngliche Partei sind eine frühere Todesbescheinigung und zugleich das Fortleben bei der angeblichen Rückgabe positiv angegeben."
    lifeDispute.findings,
  row "NOTICE-MISSING" "Die notarielle Rückgabe ist qualifiziert, aber die Belehrung über ihre Wirkung ist ausdrücklich ausgeblieben."
    (notarialReturn.findings (some {notice with legalEffectWasExplained := .no}))]

end Examples

def package : Package := ⟨"inheritance-contract-custody",
  "Ablieferung, Eröffnung und gemeinsame Rücknahme von Erbverträgen nach § 2300 BGB",Examples.cases⟩

end GermanLegalLean.BGB.InheritanceContractCustody
