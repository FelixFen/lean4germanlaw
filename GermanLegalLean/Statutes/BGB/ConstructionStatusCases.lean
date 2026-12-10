import GermanLegalLean.Statutes.BGB.ConstructionStatusAssessment
import GermanLegalLean.Statutes.BGB.ConstructionFinalAccounts
import GermanLegalLean.Statutes.BGB.ConstructionTerminationForm

namespace GermanLegalLean.BGB.ConstructionStatusCases

open AvoidanceGrounds (Moment)
open ConstructionStatusAssessment
open ConstructionFinalAccounts
open ConstructionTerminationForm.Examples (construction date project review)
open WorkAcceptance (Scope Key ActualAcceptance)
open WorkContracts (Review caseFor finding)
open WorkRemuneration (Fee DownstreamEvent DownstreamPromise Acceleration SecurityRequirement)
open Std.Time

def key : Key := ⟨project,.whole⟩
def scope : Scope := ⟨review,.whole,.unknown⟩
def refusal : RefusalOfAcceptance := ⟨key,"Verweigerung A33",project.customer,project.contractor,.occurred (date 6),
  ["Abweichung an der Entwässerung"],.yes⟩
def request : Request := ⟨key,"Zustandsverlangen V13",refusal.id,.occurred (date 7),.yes⟩
def meeting : Appointment := ⟨key,request.id,"Termin T5",.occurred (date 10),
  .setByContractor (.occurred (date 8)) .yes .yes,.yes⟩
def absent : Nonattendance := ⟨meeting,.yes,.noExcuseAfterReview .yes⟩
def unforeseeable : AbsenceReason := ⟨meeting.id,"Nicht vorwerfbare Verhinderung",.no,.yes,.occurred (date 10),.yes⟩
def excused : Nonattendance := {absent with reasons := .examined unforeseeable .yes}
def joint : StatusDocument :=
  ⟨key,request.id,"Protokoll P4",.occurred (date 11),.found (date 11).day,.yes,.yes,["Dichtungsfall M3"],.yes⟩
def unilateral : StatusDocument := {joint with id := "Einseitige Feststellung U3", customerSignature := .no}
def copy : CopyDelivery := ⟨key,unilateral.id,.occurred (date 12),.yes⟩
def omitted : OmittedDefect := ⟨key,joint.id,"Riss R1",.occurred (date 12),.yes,.yes,.no,.no,.no⟩

def sept (d : Day.Ordinal) : Moment := WorkContracts.Examples.day 2031 9 d
def oct (d : Day.Ordinal) : Moment := WorkContracts.Examples.day 2031 10 d
def ruler : Review := {review with asOf := oct 15}
def invoiceScope : Scope := ⟨ruler,.whole,.unknown⟩
def fee : Fee := ⟨key,"Werklohn R20",.yes,.unknown,.yes,.found 930000⟩
def finalInvoice : Invoice :=
  ⟨key,fee.id,"Schlussrechnung R20",project.contractor,project.customer,.occurred (sept 4),.yes,.yes,.yes⟩
def calendar : InvoiceCalendar := ⟨finalInvoice.id,"vereinbarter Erklärungsort E",.yes,
  [⟨(oct 6).day,"vereinbarter Erklärungsort E",.no⟩]⟩
def file : InvoiceReview := ⟨finalInvoice,calendar,⟨finalInvoice.id,[],.yes⟩⟩
def flawed : InvoiceReview := {file with invoice.clearlyListsRenderedServices := .no}
def timely : Objection := ⟨key,finalInvoice.id,"Einwendung E7",.occurred (oct 6),.yes,.yes⟩
def foreignObjection : Objection := {timely with invoice := "Schlussrechnung M63"}
def unidentifiedObjection : Objection := {timely with invoice := ""}
def accepted : ActualAcceptance := ⟨key,"Abnahme B6",project.customer,.occurred (sept 10),.yes⟩
def acceptedGround : FeeGround := .accepted (.actual accepted)
def downstreamPromise : DownstreamPromise :=
  ⟨key,"Versprechen Z9",project.customer,"Nachgelagerter Dritter",.occurred (date 4),.yes⟩
def paidByThird : DownstreamEvent :=
  ⟨key,downstreamPromise.id,.occurred (oct 5),.yes,.yes,.yes,.found 390000⟩
def acceleration : Acceleration := .thirdPaid paidByThird
def equivalentSecurity : WorkRemuneration.Security :=
  ⟨key,downstreamPromise.id,"Mängelsicherheit MS", "Gleichwertige Sicherheit GS",.occurred (oct 8),.yes,.yes⟩
def checkedSecurity : SecurityRequirement :=
  ⟨key,downstreamPromise.id,.occurred (oct 5),.found (some "Mängelsicherheit MS"),.found (some equivalentSecurity)⟩
def accelerated : FeeGround := .downstream downstreamPromise acceleration checkedSecurity
def openIssue (g : Guard) : Bool := !(g.established || g.established false)

set_option maxRecDepth 8192
set_option maxHeartbeats 25000000

theorem refusal_with_named_defects_requires_joint_assistance_and_signature_binds_the_document :
    (request.cooperationOwed refusal scope construction).established ∧
    (request.cooperationOwed {refusal with statedDefects := []} scope construction).established false ∧
    ((Assessment.joint .yes).effective joint request refusal scope construction).established ∧
    ((Assessment.joint .yes).effective {joint with dated := .unknown} request refusal scope construction).established ∧
    ((Assessment.joint .yes).effective {joint with customerSignature := .no} request refusal scope construction).established false :=
  by decide

theorem unilateral_requires_the_correct_qualified_appointment_and_unexcused_absence :
    (absent.unilateralAllowed request refusal scope construction).established ∧
    ({absent with appointment.basis := .agreed .yes}.unilateralAllowed request refusal scope construction).established ∧
    (excused.unilateralAllowed request refusal scope construction).established false ∧
    ({absent with appointment.basis := .setByContractor (.occurred (date 8)) .yes .no}.unilateralAllowed
      request refusal scope construction).established false ∧
    ((Assessment.unilateral absent).effective {unilateral with dated := .found (date 9).day}
      request refusal scope construction).established false ∧
    (copy.provided absent unilateral request refusal scope construction).established ∧
    ({copy with received := .absent}.provided absent unilateral request refusal scope construction).established false :=
  by decide

theorem omitted_obvious_defect_triggers_two_distinct_rebuttable_presumptions :
    (omitted.presumed (.joint .yes) joint request refusal scope construction false).established ∧
    (omitted.presumed (.joint .yes) joint request refusal scope construction true).established ∧
    (omitted.presumed (.joint .yes) {joint with recordedDefects := [omitted.id]} request refusal scope construction
      false).established false ∧
    ({omitted with natureRulesOutCustomerCause := .yes}.presumed (.joint .yes) joint request refusal scope construction
      true).established false ∧
    ({omitted with contraryProofOnTime := .yes}.presumed (.joint .yes) joint request refusal scope construction
      false).established false := by decide

theorem unilateral_presumptions_require_delivery_of_the_copy_separately_from_authorization :
    let e := {omitted with document := unilateral.id}
    let mode := Assessment.unilateral absent
    (absent.unilateralAllowed request refusal scope construction).established ∧
    (mode.effective unilateral request refusal scope construction).established ∧
    (e.presumed mode unilateral request refusal scope construction false (some copy)).established ∧
    (e.presumed mode unilateral request refusal scope construction true (some copy)).established ∧
    let missing := {copy with received := .absent}
    (e.presumed mode unilateral request refusal scope construction false (some missing)).established false ∧
    (e.presumed mode unilateral request refusal scope construction true (some missing)).established false ∧
    openIssue (e.presumed mode unilateral request refusal scope construction false) := by decide

theorem calendar_works_for_last_day_weekend_and_reasoned_objection :
    (calendar.firstAfterThirtyDays finalInvoice).map (·.day) = some (oct 7).day ∧
    (flawed.deemed fee invoiceScope).established ∧
    ({flawed with objections.objections := [timely]}.deemed fee invoiceScope).established false ∧
    ({flawed with objections.objections := [{timely with legallyReasoned := .no}]}.deemed fee invoiceScope).established ∧
    openIssue ({flawed with objections.allThroughDeadlineEstablished := .unknown}.deemed fee invoiceScope) ∧
    openIssue ({flawed with calendar.holidays := []}.deemed fee invoiceScope) := by decide

theorem only_objections_of_the_examined_invoice_can_bar_its_deemed_verifiability :
    ({flawed with objections.objections := [foreignObjection]}.deemed fee invoiceScope).established ∧
    ({flawed with objections.objections := [foreignObjection,timely]}.deemed fee invoiceScope).established false ∧
    openIssue ({flawed with objections.objections := [unidentifiedObjection]}.deemed fee invoiceScope) ∧
    openIssue ({flawed with objections.objections :=
      [{timely with key.part := .identified "Dacharbeiten"}]}.deemed fee invoiceScope) ∧
    openIssue ({flawed with objections := ⟨finalInvoice.id,[foreignObjection],.unknown⟩}.deemed fee invoiceScope) :=
  by decide

theorem maturity_preserves_section_641_two_extent_and_later_corresponding_security :
    ((constructionMaturity construction acceptedGround file fee invoiceScope).payableBy.map (·.day)) =
      some (sept 10).day ∧
    ((constructionMaturity construction acceptedGround flawed fee invoiceScope).payableBy.map (·.day)) =
      some (oct 7).day ∧
    ((constructionMaturity construction accelerated flawed fee invoiceScope).payableBy.map (·.day)) =
      some (oct 8).day ∧
    (constructionMaturity construction accelerated flawed fee invoiceScope).appliesToFeeCents = some 390000 ∧
    (constructionMaturity construction (.downstream downstreamPromise acceleration
       {checkedSecurity with equivalent := .found none}) flawed fee invoiceScope).guard.established false ∧
    (constructionMaturity construction acceptedGround {file with invoice.received := .absent} fee invoiceScope).guard.established
      false := by decide

private def jointCase (id description : String) (a : RefusalOfAcceptance) (p : StatusDocument)
    (e : OmittedDefect := omitted) : PackageCase :=
  let doc := Guard.all [request.cooperationOwed a scope construction,p.bound request scope jointSignSource]
  let presumed := fun attribution => e.presumed (.joint .yes) p request a scope construction attribution
  caseFor id description review [
    finding review "besteller-owes-joint-cooperation" [cooperationSource]
      "Besteller wirkt nach qualifizierter Abnahmeverweigerung auf Verlangen an der Zustandsfeststellung mit."
      (request.cooperationOwed a scope construction),
    finding review "joint-assessment-date-should-be-stated" [jointDateSource]
      "Tag der Anfertigung soll für die gemeinsame Zustandsfeststellung angegeben werden." doc,
    finding review "joint-assessment-date-confirmed" [jointDateSource]
      "Die angegebene Datierung der gemeinsamen Zustandsfeststellung entspricht der Anfertigung."
      (.all [doc,p.dateConfirmed jointDateSource]),
    finding review "joint-assessment-signed-by-both" [jointSignSource]
      "Beide Vertragsparteien haben dieselbe gemeinsame Zustandsfeststellung unterschrieben." (.all [doc,p.bothSign]),
    finding review "defect-presumed-later" [lateDefectSource]
      "Für den bezeichneten Mangel trägt die widerlegbare Vermutung einer Entstehung nach der Zustandsfeststellung."
      (presumed false),
    finding review "customer-presumed-responsible-for-defect" [buyerFaultSource]
      "Für den bezeichneten Mangel trägt die widerlegbare Vermutung der Verantwortlichkeit des Bestellers."
      (presumed true),
    finding review "nature-of-defect-bars-presumptions" [impossibleCauseSource]
      "Die Art des bezeichneten Mangels schließt seine Verursachung durch den Besteller aus."
      (.all [(Assessment.joint .yes).effective p request a scope construction,e.exception p scope])]

private def unaryCase (id description : String) (n : Nonattendance) (p : StatusDocument)
    (c : CopyDelivery := copy) : PackageCase :=
  let relevant := n.unilateralAllowed request refusal scope construction
  let prepared := (Assessment.unilateral n).effective p request refusal scope construction
  let defect := {omitted with document := p.id}
  caseFor id description review [
    finding review "may-conduct-unilateral-assessment" [unilateralSource]
      "Unternehmer kann die Zustandsfeststellung einseitig vornehmen." relevant,
    finding review "excused-nonattendance-bars-unilateral-assessment" [excuseSource]
      "Das nicht zu vertretende und unverzüglich mitgeteilte Fernbleiben schließt diesen einseitigen Weg aus."
      (.all [n.qualified request refusal scope construction,n.reasons.excused n.appointment scope]),
    finding review "unilateral-assessment-dated-and-signed" [unaryFormSource]
      "Der Unternehmer hat diese einseitige Zustandsfeststellung datiert und unterzeichnet." prepared,
    finding review "copy-should-be-provided" [copySource]
      "Der Unternehmer muss dem Besteller die Abschrift der einseitigen Zustandsfeststellung zur Verfügung stellen."
      (.all [relevant,p.bound request scope copySource]),
    finding review "copy-of-unilateral-assessment-provided" [copySource]
      "Die Abschrift wurde dem Besteller zur Verfügung gestellt." (c.provided n p request refusal scope construction),
    finding review "unilateral-defect-presumed-later" [lateDefectSource]
      "Für den bezeichneten Mangel trägt die widerlegbare Vermutung späterer Entstehung."
      (defect.presumed (.unilateral n) p request refusal scope construction false (some c)),
    finding review "unilateral-customer-presumed-responsible" [buyerFaultSource]
      "Für den bezeichneten Mangel trägt die widerlegbare Vermutung der Verantwortlichkeit des Bestellers."
      (defect.presumed (.unilateral n) p request refusal scope construction true (some c))]

private def invoiceCase (id description : String) (q : FeeGround) (x : InvoiceReview) : PackageCase :=
  let amount := constructionMaturity construction q x fee invoiceScope
  let due := q.maturity fee invoiceScope
  caseFor id description ruler [
    finding ruler "acceptance-or-equivalent-641-two" [acceptanceSource]
      "Die Abnahme oder ein gesetzlicher Grund nach § 641 Abs. 2 trägt im geprüften Umfang." due.guard,
    finding ruler "final-invoice-actually-verifiable" [verifySource]
      "Die Schlussrechnung enthält eine übersichtliche und für den Besteller nachvollziehbare Aufstellung der erbrachten Leistungen."
      (x.invoice.verifiable fee invoiceScope),
    finding ruler "final-invoice-deemed-verifiable" [deemSource]
      "Die Schlussrechnung gilt nach Ablauf der Dreißigtagefrist als prüffähig."
      (x.deemed fee invoiceScope),
    {finding ruler "construction-fee-payable-on-two-conditions" [acceptanceSource,invoiceSource]
      (amount.appliesToFeeCents.elim "Die Fälligkeitsvoraussetzungen der Vergütung werden geprüft."
        (fun cents => s!"Die zugeordnete Vergütung ist in Höhe von {cents} Cent fällig."))
      amount.guard with eventAt := amount.payableBy.bind Moment.tick?}]

def cases : List PackageCase := [
  jointCase "650g-GEMEINSAME-FESTSTELLUNG" "Nach Abnahmeverweigerung mit Mängelangabe wird das gemeinsame Protokoll unterschrieben."
    refusal joint,
  jointCase "650g-VERWEIGERUNG-OHNE-MAENGELANGABE" "Der Besteller verweigert die Abnahme. Einen Mangel benennt er nicht."
    {refusal with statedDefects := []} joint,
  jointCase "650g-GEMEINSAM-OHNE-TAGESANGABE" "Beide Parteien unterschreiben. Eine Tagesangabe ist nicht belegt."
    refusal {joint with dated := .unknown},
  jointCase "650g-GEMEINSAM-OHNE-BESTELLERUNTERSCHRIFT" "Die erforderliche Unterschrift des Bestellers fehlt."
    refusal {joint with customerSignature := .no},
  jointCase "650g-ART-SCHLIESST-VERURSACHUNG-AUS" "Der nach seiner Art nicht vom Besteller verursachbare Mangel wurde nicht angegeben."
    refusal joint {omitted with natureRulesOutCustomerCause := .yes},
  jointCase "650g-MANGEL-IM-PROTOKOLL" "Der bezeichnete Mangel wurde in der Zustandsfeststellung ausdrücklich angegeben."
    refusal {joint with recordedDefects := [omitted.id]},
  jointCase "650g-GEGENBEWEIS-ZUM-ENTSTEHUNGSZEITPUNKT" "Ein eigenständig zugeordneter Gegenbeweis betrifft den Entstehungszeitpunkt."
    refusal joint {omitted with contraryProofOnTime := .yes},
  unaryCase "650g-EINSEITIG-NACH-FERNBLEIBEN" "Der Besteller bleibt einem angemessen bestimmten Termin fern. Die Abschrift wird übergeben."
    absent unilateral,
  unaryCase "650g-TERMIN-NICHT-ANGEMESSEN" "Der Unternehmer hat den Termin nicht innerhalb einer angemessenen Frist bestimmt."
    {absent with appointment.basis := .setByContractor (.occurred (date 8)) .yes .no} unilateral,
  unaryCase "650g-FERNBLEIBEN-ENTSCHULDIGT" "Der Besteller hat den nicht zu vertretenden Grund unverzüglich mitgeteilt." excused unilateral,
  unaryCase "650g-EINSEITIG-ABSCHRIFT-FEHLT" "Die einseitige Feststellung ist erstellt. Die Abschrift wurde dem Besteller nicht zur Verfügung gestellt."
    absent unilateral {copy with received := .absent},
  invoiceCase "650g-FAELLIG-ABNAHME-UND-RECHNUNG" "Die prüffähige Schlussrechnung liegt vor. Mit der Abnahme wird die Vergütung fällig."
    acceptedGround file,
  invoiceCase "650g-RECHNUNGSFIKTION-NACH-WOCHENENDE" "Die Dreißigtagefrist endet nach Wochenendverschiebung. Qualifizierte Einwendungen sind ausgeschlossen."
    acceptedGround flawed,
  invoiceCase "650g-BEGRUENDETER-EINWAND-LETZTER-TAG" "Am letzten Tag ging ein begründeter Einwand gegen die Prüffähigkeit zu."
    acceptedGround {flawed with objections.objections := [timely]},
  invoiceCase "650g-EINWAND-AKTE-OFFEN" "Ob der Besteller bis zum Fristende begründete Einwendungen erhoben hat, bleibt offen."
    acceptedGround {flawed with objections.allThroughDeadlineEstablished := .unknown},
  invoiceCase "650g-EINWAND-ZU-ANDERER-RECHNUNG" "Der einzige belegte Einwand ist eindeutig einer anderen Schlussrechnung zugeordnet. Die Akte ist vollständig."
    acceptedGround {flawed with objections.objections := [foreignObjection]},
  invoiceCase "650g-RECHNUNGSZUORDNUNG-EINWAND-OFFEN" "Ein fristgerecht zugegangener Einwand ist keiner bestimmten Schlussrechnung zugeordnet."
    acceptedGround {flawed with objections.objections := [unidentifiedObjection]},
  invoiceCase "650g-ABNAHME-ERSETZT-DURCH-641" "Eine teilweise Drittzahlung und die später erbrachte entsprechende Sicherheit begründen Fälligkeit im Teilumfang."
    accelerated flawed,
  invoiceCase "650g-641-SICHERHEIT-FEHLT" "Nach der Drittzahlung fehlt dem Besteller weiterhin die entsprechende Sicherheit."
    (.downstream downstreamPromise acceleration {checkedSecurity with equivalent := .found none}) flawed,
  invoiceCase "650g-ABNAHME-OHNE-SCHLUSSRECHNUNG" "Abnahme ist erfolgt. Die Schlussrechnung ist nachweislich noch nicht zugegangen."
    acceptedGround {file with invoice.received := .absent}
]

def package : Package := ⟨"construction-status-and-final-account","Zustandsfeststellung, Schlussrechnung und Kündigungsform nach §§ 650g–650h BGB",
  cases ++ ConstructionTerminationForm.Examples.cases⟩

end GermanLegalLean.BGB.ConstructionStatusCases
