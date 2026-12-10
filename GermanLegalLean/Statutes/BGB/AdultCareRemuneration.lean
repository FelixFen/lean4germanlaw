import GermanLegalLean.Statutes.BGB.AdultCareTermination

namespace GermanLegalLean.BGB.AdultCareRemuneration

open AdultCareAppointment
open AdultCareTermination (CareKey CareReview)
open AdultCareJudicialOversight (OfficeKey)
open AdultCareApprovalProcedure (CaseFile before)
open AdultCareDepositBlocking (verifiedAt verifiedEvent)
open AdultCareTransactionApprovals (fact gap report)
open KinshipAndParentage (Event)

abbrev volunteerRegimeId := "bgb.1875.1.1.volunteer-regime"
abbrev vbvgRegimeId := "bgb.1875.2.1.vbvg-regime"
abbrev ordinaryExclusionId := "bgb.1876.1.default-no-volunteer-remuneration"
abbrev discretionaryId := "bgb.1876.2.court-may-award-reasonable-remuneration"
abbrev workloadId := "bgb.1876.2.1.extent-or-difficulty-justifies-award"
abbrev meansId := "bgb.1876.2.2.recipient-is-not-indigent"

inductive Route where
  | volunteerBgb | professionalVbvg
  deriving BEq, Repr

inductive Category where
  | volunteer
  | independentProfessional
  | associationEmployee
  | careAssociation
  | authorityCaretaker
  | careAuthority
  deriving BEq, Repr

def Category.route : Category → Route
  | .volunteer => .volunteerBgb
  | _ => .professionalVbvg

structure Classification where
  care : CareKey
  office : OfficeKey
  checkedAt : Tick
  category : Category
  establishedForThatOffice : Evidence := .unknown
  deriving Repr

structure PaymentKey where
  care : CareKey
  office : OfficeKey
  management : String
  deriving BEq, Repr

structure PaymentReview where
  care : CareReview
  office : Scope.Facts
  management : String
  classification : CaseFile Classification := .unknown
  deriving Repr

def PaymentReview.key (r : PaymentReview) : PaymentKey :=
  ⟨r.care.key,OfficeKey.of r.office,r.management⟩

def PaymentReview.identified (r : PaymentReview) (source : String) : Guard :=
  if !sameCase r.care.context r.office.order.context || r.care.court != r.office.order.court then
    gap source "Das Amt gehört zu genau dieser Betreuung und zum zuständigen Gericht"
  else .all [r.care.identified source,r.office.active source,
    .check "Die Leistungen aus genau diesem Amt sind als Vergütungsgegenstand bezeichnet" !r.management.isEmpty,
    .check "Das frühere oder gegenwärtige Amt ist beim Aktenstand belegt"
      (r.office.order.context.asOf ≤ r.care.context.asOf)]

def Classification.routesTo (f : Classification) (r : PaymentReview) (route : Route) (source : String) : Guard :=
  if f.care != r.key.care || f.office != r.key.office || f.checkedAt != r.office.order.context.asOf then
    gap source "Die Einordnung betrifft gerade dieses Amt und den Zeitpunkt der geprüften Amtsführung"
  else match f.establishedForThatOffice with
  | .yes => .check "Festgestellte Kategorie der Amtsführung fällt unter dieses Vergütungsrecht" (f.category.route == route)
  | .disputed => fact source "Kategorie dieser konkreten Amtsführung ist streitig" .disputed
  | _ => gap source "Die Kategorie der konkret geprüften Amtsführung ist noch festzustellen"

def PaymentReview.regime (r : PaymentReview) (route : Route) : Guard :=
  let source := match route with
    | .volunteerBgb => volunteerRegimeId
    | .professionalVbvg => vbvgRegimeId
  .all [r.identified source,
    match r.classification with
    | .absentAfterReview => gap source "Fehlende Rolleneinordnung lässt das einschlägige Vergütungsrecht offen"
    | _ => r.classification.check source "Die konkrete Amtsführung ist rechtlich eingeordnet" (·.routesTo r route source)]

structure AwardProposal where
  caseKey : PaymentKey
  reference : String
  reviewedAt : Tick
  proposedCents : Nat
  extentJustifiesPayment : Evidence := .unknown
  difficultyJustifiesPayment : Evidence := .unknown
  residentNotIndigentForThisRemuneration : Evidence := .unknown
  amountReasonableForTheseServices : Evidence := .unknown
  deriving Repr

def AwardProposal.serviceFactors (f : AwardProposal) : Guard :=
  .any [fact workloadId "Der konkrete Umfang der Angelegenheiten rechtfertigt Vergütung" f.extentJustifiesPayment,
    fact workloadId "Die konkrete Schwierigkeit der Angelegenheiten rechtfertigt Vergütung" f.difficultyJustifiesPayment]

def AwardProposal.specialCircumstances (f : AwardProposal) (r : PaymentReview) : Guard :=
  if f.caseKey != r.key then
    gap discretionaryId "Ermessensprüfung betrifft die bezeichneten Leistungen dieses Amts"
  else .all [r.identified discretionaryId,
    .check "Konkrete Vergütungsprüfung und ihr Prüfungszeitpunkt sind bezeichnet"
      (!f.reference.isEmpty && r.office.order.context.asOf ≤ f.reviewedAt && f.reviewedAt ≤ r.care.context.asOf),
    f.serviceFactors,
    fact meansId "Die betreute Person ist für die konkret beurteilte Vergütung nicht mittellos" f.residentNotIndigentForThisRemuneration]

def AwardProposal.mayGrant (f : AwardProposal) (r : PaymentReview) : Guard := .all [
  r.regime .volunteerBgb,f.specialCircumstances r,
  .check "Der zu bewilligende Vergütungsbetrag ist positiv" (0 < f.proposedCents),
  fact discretionaryId "Der bezifferte Vergütungsbetrag ist für diese Amtsführung angemessen"
    f.amountReasonableForTheseServices]

structure Award where
  caseKey : PaymentKey
  proposal : String
  reference : String
  amountCents : Nat
  issued : CaseEvent
  effective : CaseEvent
  legallyIdentifiedRecipient : String
  thisIsAnOperativeAwardForThisPersonAndWork : Evidence := .unknown
  deriving Repr

def Award.effectiveFor (x : Award) (r : PaymentReview) (f : AwardProposal) : Guard :=
  let source := discretionaryId
  let court := r.care.court
  let context := r.care.context
  if x.caseKey != r.key || f.caseKey != r.key || x.proposal != f.reference ||
      f.reference.isEmpty || x.reference.isEmpty then
    gap source "Bewilligungsbeschluss betrifft genau den Vergütungsgegenstand und die geprüfte Amtsführung"
  else .all [
    (verifiedEvent x.issued).forSubject context court x.reference source
      "Der konkret bezeichnete Bewilligungsbeschluss des zuständigen Gerichts ist erlassen" context.asOf,
    (verifiedEvent x.effective).forSubject context court x.reference source
      "Das rechtlich maßgebliche Wirksamkeitsereignis der konkreten Bewilligung ist belegt" context.asOf,
    x.effective.forRecipient x.legallyIdentifiedRecipient source,
    before source "Bewilligung wird beim oder nach dem Erlass wirksam" (verifiedAt x.issued) (verifiedAt x.effective) true,
    match verifiedAt x.issued with
    | some t => .check "Ermessensgrundlagen und Erlass beziehen sich auf dieselbe Entscheidungslage" (t == f.reviewedAt)
    | none => gap source "Der Zeitpunkt der gerichtlichen Bewilligung ist geklärt",
    .check "Die zugeordnete Bewilligung deckt den genau bezifferten positiven Betrag"
      (x.amountCents == f.proposedCents && 0 < x.amountCents),
    fact source "Beschluss gilt rechtlich für die konkret geprüfte Vergütung dieser Person" x.thisIsAnOperativeAwardForThisPersonAndWork]

def PaymentReview.awardEstablished (r : PaymentReview) (f : AwardProposal) (x : CaseFile Award) : Guard :=
  .all [r.regime .volunteerBgb,
    x.check discretionaryId "Eine Bewilligung für diesen Vergütungsgegenstand liegt vor" (·.effectiveFor r f)]

def PaymentReview.noAwardForThisClaim (r : PaymentReview) (f : AwardProposal) (x : CaseFile Award) : Guard :=
  if f.caseKey != r.key || f.reference.isEmpty then
    gap ordinaryExclusionId "Die Vergütungsakte und der geforderte Betrag betreffen dieses Ehrenamt"
  else .all [r.regime .volunteerBgb,.deny (r.awardEstablished f x)]

def PaymentReview.findings (r : PaymentReview) (f : AwardProposal) (x : CaseFile Award) : List (Branch String) :=
  let emit := report "adult-care-remuneration" r.management
  [emit "volunteer-rules-apply" [volunteerRegimeId]
    "Für Vergütung und Aufwendungsersatz dieser ehrenamtlichen Betreuung gilt der Untertitel 5 des BGB."
    (r.regime .volunteerBgb) (some r.office.order.context.asOf),
   emit "vbvg-applies" [vbvgRegimeId]
    "Vergütung und Aufwendungsersatz dieser beruflichen oder institutionellen Betreuung richten sich nach dem VBVG."
    (r.regime .professionalVbvg) (some r.office.order.context.asOf),
   emit "no-ordinary-volunteer-fee-claim" [ordinaryExclusionId]
    "Für diese Vergütung ehrenamtlicher Amtsführung besteht kein Anspruch aus § 1876, da die entsprechende Bewilligung ausgeschlossen ist."
    (r.noAwardForThisClaim f x) none,
   emit "grounds-for-volunteer-award" [discretionaryId,workloadId,meansId]
    ("Das Gericht kann für diese ehrenamtliche Amtsführung die geprüfte Vergütung in Höhe von " ++
      toString f.proposedCents ++ " Cent bewilligen.")
    (f.mayGrant r) (some f.reviewedAt),
   emit "specific-award-established" [discretionaryId]
    ("Die wirksame Bewilligung der zugeordneten Vergütung in Höhe von " ++ toString f.proposedCents ++ " Cent ist belegt.")
    (r.awardEstablished f x) (x.data?.bind fun a => verifiedAt a.effective)]

namespace Examples

private def context : CaseRef := ⟨"XVII 715","Adil Kannen",210⟩
private def court := "Betreuungsgericht Rosental"
private def holder := "Eva Kolb"
private def care : CareReview := ⟨context,court,"Betreuung A21",.yes⟩

private def event (name actor recipient subject : String) (when : Tick) : CaseEvent :=
  ⟨context.docket,context.person,name,actor,recipient,subject,Event.known when,.yes⟩

private def officeHolder : Category → String
  | .careAssociation => "Betreuungsverein Rosental e.V."
  | .careAuthority => "Betreuungsbehörde Rosental"
  | _ => holder

private def scope (role : Category) : Scope.Facts :=
  let c := {context with asOf := 88}
  let reference := "Bestellung K17"
  let appointee := officeHolder role
  let order : CourtOrder := {
    context := c
    court
    reference
    holder := appointee
    issued := event "E K17" court "Gerichtsakte" reference 12
    appointsThisHolderInThisCase := .yes
    notice := .ordinary (event "B K17" court appointee reference 17) }
  ⟨order,[⟨.ordinary "Vermögenssorge",.yes,.no⟩],.yes,
    .ordinary ⟨{c with asOf := 12},court,reference,order.issued.eventId,some 48,.yes⟩,.yes⟩

private def classification (role : Category) : Classification :=
  ⟨care.key,OfficeKey.of (scope role),88,role,.yes⟩
private def matters (role : Category) : PaymentReview :=
  ⟨care,scope role,"Verwaltung eines umstrittenen Grundstücksanteils G4",.documented (classification role) .yes⟩
private def voluntary := matters .volunteer
private def professional := matters .independentProfessional
private def proposal : AwardProposal := ⟨voluntary.key,"Vergütungsantrag V20",185,22000,.no,.yes,.yes,.yes⟩
private def order : Award := ⟨voluntary.key,proposal.reference,"Bewilligung B25",22000,
  event "E B25" court "Gerichtsakte" "Bewilligung B25" 185,
  event "B B25" court holder "Bewilligung B25" 189,holder,.yes⟩
private def awarded : CaseFile Award := .documented order .yes
private def no (g : Guard) : Bool := g.established false
private def opened (g : Guard) : Bool := !g.established && !g.established false

theorem applicable_regime_depends_on_the_category_in_this_particular_care :
    let wrongCare := {classification .volunteer with care := {care.key with reference := "Frühere Betreuung"}}
    (voluntary.regime .volunteerBgb).established ∧ no (voluntary.regime .professionalVbvg) ∧
    (professional.regime .professionalVbvg).established ∧ no (professional.regime .volunteerBgb) ∧
    ((matters .associationEmployee).regime .professionalVbvg).established ∧
    ((matters .careAssociation).regime .professionalVbvg).established ∧
    ((matters .authorityCaretaker).regime .professionalVbvg).established ∧
    ((matters .careAuthority).regime .professionalVbvg).established ∧
    opened ({voluntary with classification := .documented wrongCare .yes}.regime .volunteerBgb) ∧
    opened ({voluntary with classification := .absentAfterReview}.regime .professionalVbvg) := by decide

theorem both_the_scope_of_work_and_ability_to_pay_can_be_decisive_independently :
    let volumeInstead := {proposal with extentJustifiesPayment := .yes,difficultyJustifiesPayment := .no}
    let simple := {proposal with difficultyJustifiesPayment := .no}
    (proposal.mayGrant voluntary).established ∧ (volumeInstead.mayGrant voluntary).established ∧
    no (simple.mayGrant voluntary) ∧
    no ({proposal with residentNotIndigentForThisRemuneration := .no}.mayGrant voluntary) ∧
    opened ({proposal with residentNotIndigentForThisRemuneration := .unknown}.mayGrant voluntary) ∧
    no ({proposal with amountReasonableForTheseServices := .no}.mayGrant voluntary) ∧
    no (proposal.mayGrant professional) := by decide

theorem discretion_alone_does_not_supply_the_court_award_and_a_foreign_notice_does_not_prove_it :
    let wrongAddressee := {order with effective := {order.effective with recipient := "Nachbarin"}}
    let differentApplication := {order with proposal := "Fremdes Verfahren"}
    let little := {order with amountCents := 15000}
    (proposal.mayGrant voluntary).established ∧
    (voluntary.noAwardForThisClaim proposal .absentAfterReview).established ∧
    opened (voluntary.noAwardForThisClaim proposal .unknown) ∧
    (voluntary.awardEstablished proposal awarded).established ∧
    no (voluntary.noAwardForThisClaim proposal awarded) ∧
    no (voluntary.awardEstablished proposal (.documented wrongAddressee .yes)) ∧
    no (voluntary.awardEstablished proposal (.documented little .yes)) ∧
    opened (voluntary.awardEstablished proposal (.documented differentApplication .yes)) := by decide

private def row (id description : String) (r : PaymentReview) (p : AwardProposal := proposal)
    (x : CaseFile Award := .absentAfterReview) : PackageCase :=
  ⟨"BETREUUNGSVERGUETUNG-" ++ id,description,r.findings p x,some r.care.context.asOf,[],[]⟩

def cases : List PackageCase := [
  row "VOLUNTEER-ELIGIBLE-NO-AWARD" "Die Schwierigkeit rechtfertigt die Vergütung. Eine einschlägige Bewilligung ist nach vollständiger Prüfung ausgeschlossen." voluntary,
  row "VOLUNTEER-ELIGIBLE-AWARDED" "Bei schwieriger Vermögenssorge sind alle Voraussetzungen nachgewiesen und das Gericht bewilligt diese Vergütung." voluntary proposal awarded,
  row "VOLUME-RATHER-THAN-DIFFICULTY" "Der Umfang der Tätigkeit rechtfertigt die Vergütung auch ohne außergewöhnliche Schwierigkeit." voluntary
    {proposal with extentJustifiesPayment := .yes,difficultyJustifiesPayment := .no},
  row "SIMPLE-AND-LIMITED-WORK" "Die Sachprüfung verneint die Rechtfertigung durch Umfang und Schwierigkeit." voluntary {proposal with difficultyJustifiesPayment := .no},
  row "INDIGENT-CARE-RECIPIENT" "Die betreute Person ist für die konkret beantragte Vergütung mittellos." voluntary {proposal with residentNotIndigentForThisRemuneration := .no},
  row "MEANS-UNDETERMINED" "Die finanzielle Voraussetzung zur konkreten Vergütung ist ungeklärt." voluntary {proposal with residentNotIndigentForThisRemuneration := .unknown},
  row "UNREASONABLE-AMOUNT" "Die beantragte Höhe ist trotz nachgewiesener Schwierigkeit unangemessen." voluntary {proposal with amountReasonableForTheseServices := .no},
  row "AWARD-RECORD-UNCERTAIN" "Der Aktenstand lässt das Vorliegen einer Bewilligung für diesen Anspruch offen." voluntary proposal .unknown,
  row "WRONG-AWARD-ADDRESSEE" "Die vermeintlich wirksam machende Bekanntgabe ist an eine unbeteiligte Nachbarin adressiert." voluntary proposal
    (.documented {order with effective := {order.effective with recipient := "Nachbarin"}} .yes),
  row "SELF-EMPLOYED-PROFESSIONAL" "Dieselbe Person führt diese klar bezeichnete Betreuung nachweislich selbständig als berufliche Betreuerin." professional,
  row "PROFESSIONAL-ASSOCIATION-EMPLOYEE" "Die Person ist als Vereinsbetreuerin in diesem Amt bestellt." (matters .associationEmployee),
  row "APPOINTED-CARE-ASSOCIATION" "Ein Betreuungsverein ist wirksam bestellt." (matters .careAssociation),
  row "APPOINTED-AUTHORITY-CARETAKER" "Die Rechtsstellung als Behördenbetreuerin ist belegt." (matters .authorityCaretaker),
  row "APPOINTED-CARE-AUTHORITY" "Die Behörde selbst ist wirksam als Betreuerin bestellt." (matters .careAuthority),
  row "ROLE-DISPUTED" "Die Einführung als freiwillige Betreuerin steht mit einem widersprechenden Befund zur Rechtsstellung in Streit."
    {voluntary with classification := .documented {classification .volunteer with establishedForThatOffice := .disputed} .yes}
]

end Examples

def package : Package := ⟨"adult-care-remuneration","Vergütungsregime und ehrenamtliche Vergütung nach §§ 1875–1876 BGB",Examples.cases⟩

end GermanLegalLean.BGB.AdultCareRemuneration
