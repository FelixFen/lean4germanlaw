import GermanLegalLean.Statutes.BGB.JointTestamentForms
import GermanLegalLean.Statutes.BGB.TestamentCustodyAndReturn

namespace GermanLegalLean.BGB.JointTestamentCustody

open JointTestamentForms (JointInstrument)
open TestamentCustodyAndReturn (Storage ActualReturn)
open InheritanceAcceptance (Observed)
open TestamentaryDesignations (Will)
open PerformanceBreach (Occurrence)

abbrev jointReturnSource := "bgb.2272.1.only-both-spouses-may-withdraw-joint-testament-under-section-2256"

private def fact (label : String) (e : Evidence) : Guard := .fact label e [jointReturnSource]
private def gap (label : String) : Guard := fact label .unknown
private def emit (id subject outcome : String) (guard : Guard) (time : Option Tick := none) : Branch String :=
  ⟨id,[jointReturnSource],subject,outcome,guard,if guard.established then time else none⟩

inductive Coupling where
  | onePersonalRelease
  | reviewedJointProcedure (actualSingleLegalWithdrawalIsProved : Evidence)
  | unknown | disputed
  deriving Repr

def Coupling.together (c : Coupling) (a b : Occurrence) : Guard :=
  if a.name == b.name && a.atTime != b.atTime && a.established == .yes && b.established == .yes then
    fact "Die gemeinsame Rückgabe ist mit derselben Ereigniskennung zu zwei verschiedenen Zeiten positiv angegeben" .disputed
  else match c with
  | .onePersonalRelease =>
    .check "Beide persönliche Entgegennahmen sind derselben tatsächlich vollzogenen Übergabe zugeordnet"
      (a.name == b.name && a.atTime == b.atTime)
  | .reviewedJointProcedure proved =>
    .all [.check "Die beiden persönlichen Beteiligungen beziehen sich auf dieselbe zeitlich verknüpfte Freigabe"
        (a.atTime == b.atTime),
      fact "Die gesondert geführten Belege betreffen dieselbe rechtlich einheitliche Rückgabe" proved]
  | .unknown => gap "Die persönlichen Handlungen gehören zu einer einheitlichen Rücknahme"
  | .disputed => fact "Einheit des Rücknahmevorgangs ist streitig" .disputed

structure JointCustody where
  joint : JointInstrument
  storage : Storage
  thisOriginalContainsDeclarationsOfBoth : Evidence := .unknown
  deriving Repr

def JointCustody.admissionOrdered (c : JointCustody) : Guard :=
  match c.joint.first.will.executed.time,c.joint.second.will.executed.time with
  | some first,some second =>
    let complete := max first second
    if c.storage.admitted.atTime < complete && c.storage.admitted.established == .yes &&
        c.thisOriginalContainsDeclarationsOfBoth == .yes then
      fact "Belegte Aufnahme beider Erklärungen in amtliche Verwahrung liegt vor einem ebenfalls belegten persönlichen Errichtungsbeitrag" .disputed
    else .check "Aufnahme in die gemeinsame amtliche Verwahrung liegt bei oder nach beiden Beiträgen"
      (complete ≤ c.storage.admitted.atTime)
  | _,_ => gap "Beide Errichtungsbeiträge sind zur belegten Aufnahme der gemeinsamen Urschrift zeitlich geordnet"

def JointCustody.bound (c : JointCustody) : Guard :=
  let order := c.admissionOrdered
  let identity := c.joint.sameSubmission c.storage.will c.joint.first jointReturnSource
  .all [c.joint.qualified jointReturnSource,identity,
    fact "Die gleiche amtlich verwahrte Urschrift enthält die persönlichen Erklärungen beider Testierenden"
      c.thisOriginalContainsDeclarationsOfBoth,
    order,
    if order.gaps.any (·.evidence == .disputed) then .top else c.storage.returnRulesApply]

def JointCustody.secondView (c : JointCustody) : Storage := {c.storage with will := c.joint.second.will}

structure JointReturn where
  matter : JointCustody
  first : ActualReturn
  second : ActualReturn
  theirActions : Coupling := .unknown
  deriving Repr

def JointReturn.commonRelease (r : JointReturn) : Guard :=
  let first := r.first.effectiveRelease r.matter.storage
  let second := r.second.effectiveRelease r.matter.secondView
  let together := if first.established && second.established && r.first.handedBack.atTime != r.second.handedBack.atTime then
    fact "Zwei tatsächlich vollständige Freigaben zu verschiedenen Zeiten sind derselben unverändert bezeichneten Verwahrung der einen Urschrift zugeordnet"
      .disputed
  else r.theirActions.together r.first.handedBack r.second.handedBack
  .all [first,second,together]

def JointReturn.qualifiedRelease (r : JointReturn) : Guard :=
  let custody := r.matter.bound
  if custody.gaps.any (·.evidence == .disputed) then custody else .all [custody,r.commonRelease]

def JointReturn.deemedRevocation (r : JointReturn) : Guard := .all [
  r.qualifiedRelease,r.matter.storage.revocableByReturnForm]

def JointReturn.inconsequentialReturn (r : JointReturn) : Guard := .all [
  r.qualifiedRelease,r.matter.storage.specialHolographic]

def JointReturn.findings (r : JointReturn) : List (Branch String) :=
  let subject := r.matter.storage.original
  let time := some (max r.first.handedBack.atTime r.second.handedBack.atTime)
  [emit "2272-shared-original-effectively-withdrawn-by-both-testators" subject
    "Beide bezeichneten Testierenden haben dieselbe amtlich verwahrte gemeinschaftliche Urkunde im einheitlichen Rücknahmevorgang persönlich zurückgenommen."
    r.qualifiedRelease time,
   emit "2272-joint-return-triggers-the-revocation-fiction-of-2256-one" subject
    "Die gemeinschaftliche Rücknahme der so beurkundeten Urschrift gilt nach § 2256 Absatz 1 als Widerruf."
    r.deemedRevocation time,
   emit "2272-joint-return-of-specially-stored-holographic-will-preserves-effectiveness" subject
    "Für die besonders verwahrte eigenhändige Erklärung ändert diese gemeinschaftliche Rücknahme gemäß § 2256 Absatz 3 ihre Wirksamkeit nicht."
    r.inconsequentialReturn time]

namespace Examples
open TestamentaryDesignations.Execution (Facts)

private def p : Will := ⟨⟨"Rücknahmesache C18","Gemeinschaftliche Rücknahme bei amtlicher Verwahrung",960,.yes⟩,
  "Gemeinschaftliches Testament C18","Linda Voss",Observed.at 300⟩
private def q : Will := {p with testator := "Sonja Voss",executed := Observed.at 300}
private def persona (w : Will) : Facts := ⟨w,.yes,.personal w.testator .yes⟩
private def joint : JointInstrument := ⟨persona p,persona q,"Wirksame Ehe Voss",.spouses .yes,.yes⟩
private def stored : Storage := ⟨p,"Amtliche Urschrift C18","Amtsgericht Ebersbach",.notarial,.otherOfficialCustody,
  ⟨"Aufnahme A0",370,.yes⟩,.yes,.yes,none⟩
private def released (w : Will) : ActualReturn := ⟨w.review.caseId,stored.original,stored.authority,
  .testatorPersonally w.testator .yes,⟨"Gemeinsame Übergabe S3",710,.yes⟩,.yes,.yes⟩
private def review : JointReturn := ⟨⟨joint,stored,.yes⟩,released p,released q,.onePersonalRelease⟩
private def handwritten : JointReturn := {
  review with
  matter.storage.establishedForm := .holographic
  matter.storage.basis := .specialUnder2248 }
private def proxy : JointReturn := {review with second.recipient := .otherPerson p.testator}
private def differentEvents : JointReturn := {review with second.handedBack := ⟨"Einzelne zweite Übergabe",715,.yes⟩}
private def linkedProcedure : JointReturn := {
  review with
  second.handedBack.name := "Gesonderter Nachweis für dieselbe Übergabe"
  theirActions := .reviewedJointProcedure .yes }
private def lateSecond : Will := {q with executed := Observed.at 405}
private def incorrectAdmission : JointCustody := {review.matter with joint.second := persona lateSecond}
private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

set_option maxRecDepth 19000
set_option maxHeartbeats 43000000

theorem the_joint_original_requires_both_personal_recipients_and_one_legally_coherent_release :
    review.qualifiedRelease.established && review.deemedRevocation.established &&
    proxy.qualifiedRelease.established false &&
    openGuard differentEvents.qualifiedRelease && disputed differentEvents.qualifiedRelease &&
    openGuard ({differentEvents with theirActions := .unknown}.qualifiedRelease) &&
    openGuard ({differentEvents with theirActions := .reviewedJointProcedure .yes}.qualifiedRelease) &&
    linkedProcedure.qualifiedRelease.established &&
    openGuard ({review with second.handedBack.atTime := 715}.qualifiedRelease) &&
    openGuard incorrectAdmission.bound && disputed incorrectAdmission.bound &&
    disputed ({review with matter := incorrectAdmission}.qualifiedRelease) := by decide

theorem the_joint_custody_procedure_does_not_remove_the_holographic_return_exception :
    handwritten.qualifiedRelease.established &&
    handwritten.inconsequentialReturn.established && handwritten.deemedRevocation.established false &&
    review.inconsequentialReturn.established false := by decide

private def row (id description : String) (f : JointReturn) : PackageCase :=
  ⟨"JTC-" ++ id,description,f.findings,some joint.asOf,[],
    ["Gegenstand ist eine konkrete gemeinsame Rücknahme der bezeichneten amtlichen Urschrift."]⟩

def cases : List PackageCase := [
  row "BOTH-RECEIVE" "Beide Ehegattinnen nehmen in derselben rechtlich wirksamen Übergabe persönlich die gemeinsame notarielle Urschrift zurück."
    review,
  row "OTHER-REPRESENTED" "Die zuerst genannte Ehegattin nimmt die Urschrift persönlich für sich und als Vertreterin der anderen in Empfang."
    proxy,
  row "NO-SECOND-RECEIPT" "Die zweite persönliche Rückgabe ist nicht belegt."
    {review with second.recipient := .unknown},
  row "TWO-TIME-SEPARATED-RELEASES" "Zwei vollständige persönliche Freigaben derselben Urschrift sind zu verschiedenen Zeiten aus derselben Verwahrung behauptet."
    differentEvents,
  row "LINKED-PROCEDURE" "Getrennt geführte Nachweise belegen in derselben Übergabe die persönliche Beteiligung beider Testierenden an der gemeinsamen Rücknahme."
    linkedProcedure,
  row "ADMISSION-BEFORE-SECOND-CONTRIBUTION" "Die Aufnahme der vollständigen gemeinschaftlichen Urschrift ist zu einem früheren Zeitpunkt als der zweite persönliche Beitrag belegt."
    {review with matter := incorrectAdmission},
  row "HANDWRITTEN-SPECIAL-CUSTODY" "Beide Ehegattinnen nehmen gemeinsam ihre besonders amtlich verwahrte eigenhändige Urschrift persönlich zurück."
    handwritten]

end Examples

def package : Package := ⟨"joint-testament-custody",
  "Rücknahme des gemeinschaftlichen Testaments aus amtlicher Verwahrung nach § 2272 BGB",Examples.cases⟩

end GermanLegalLean.BGB.JointTestamentCustody
