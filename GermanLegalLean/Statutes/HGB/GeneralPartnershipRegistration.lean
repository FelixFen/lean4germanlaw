import GermanLegalLean.Statutes.HGB.GeneralPartnership
import GermanLegalLean.Statutes.HGB.CommercialRegisterFiling

namespace GermanLegalLean.HGB.GeneralPartnershipRegistration

open BGB.AvoidanceGrounds (Moment Observation)

abbrev venueSource := "hgb.106.1.1.court-at-company-seat"
abbrev firmSource := "hgb.106.2.1.1.a.company-firm"
abbrev seatSource := "hgb.106.2.1.1.b.company-seat"
abbrev addressSource := "hgb.106.2.1.1.c.eu-business-address"
abbrev naturalPartnerSource := "hgb.106.2.1.2.a.natural-person-partner-details"
abbrev entityPartnerSource := "hgb.106.2.1.2.b.entity-partner-details"
abbrev authoritySource := "hgb.106.2.1.3.declare-partners-representation"
abbrev assuranceSource := "hgb.106.2.1.4.no-prior-registration-assurance"
abbrev sourceCourtSource := "hgb.106.3.1.application-to-source-register"
abbrev transferApplicationSource := "hgb.106.4.1.1.status-change-applied-for"
abbrev notationSource := "hgb.106.4.1.2.status-change-notation"
abbrev transmissionSource := "hgb.106.4.1.3.case-referred-to-commercial-register-court"
abbrev procedureSource := "hgb.106.4.2.apply-bgb-status-change-procedure"
abbrev dataRemainSource := "hgb.106.4.3.registration-data-still-required"
abbrev originDetailsSource := "hgb.106.5.1.record-origin-court-name-and-number"
abbrev entryNoticeSource := "hgb.106.5.2.notify-origin-of-entry-date-and-number"
abbrev rejectionNoticeSource := "hgb.106.5.3.notify-origin-of-final-rejection"
abbrev changesSource := "hgb.106.6.1.report-changed-registered-facts"
abbrev unanimousSource := "hgb.106.7.1.filing-by-all-partners"
abbrev withoutHeirsSource := "hgb.106.7.2.death-and-special-obstacle-to-heirs"
abbrev companyOnlySource := "hgb.106.7.3.company-files-address-only"

inductive OriginRegister where
  | civilPartnership | professionalPartnership
  deriving BEq, Repr

structure PriorEntry where
  kind : OriginRegister
  court : String
  name : String
  number : String
  relatesToCompany : Evidence
  deriving Repr

inductive RegistrationHistory where
  | noPriorEntry | previous (entry : PriorEntry) | unresolved
  deriving Repr

structure Review where
  company : GeneralPartnership.Company
  seat : String
  competentCourt : String
  history : RegistrationHistory
  deriving Repr

def Review.scope (r : Review) (source : String) : Guard := .all [
  r.company.assessment.scope source,
  r.company.constituted,
  .any [
    r.company.commercialPurpose,
    .fact "Die Gesellschaft ist zur freiwilligen Eintragung berechtigt" r.company.qualifyingBasisUnder107 [source]]]

def Review.directRoute (r : Review) : Guard :=
  match r.history with
  | .noPriorEntry => .top
  | .previous _ => .bottom
  | .unresolved => .fact "Das Fehlen einer früheren Registereintragung steht fest" .unknown [assuranceSource]

def PriorEntry.matches (entry : PriorEntry) (source : String) : Guard := .all [
  .check "Gericht, Name und Registernummer der bisherigen Eintragung sind bezeichnet"
    (!entry.court.isEmpty && !entry.name.isEmpty && !entry.number.isEmpty),
  .fact "Die bisherige Eintragung betrifft dieselbe Gesellschaft" entry.relatesToCompany [source]]

inductive PartnerDetails where
  | naturalPerson (surname givenNames residence : String) (birthRecorded : Evidence)
  | entity (name legalForm seat : String) (registrationRequired : Evidence) (court number : String)
  | unresolved
  deriving Repr

structure PartnerDeclaration where
  partnerId : String
  details : PartnerDetails
  matchesPartner : Evidence
  deriving Repr

def PartnerDeclaration.naturalDetails (p : PartnerDeclaration) : Guard :=
  match p.details with
  | .naturalPerson surname givenNames residence birthRecorded => .all [
    .check "Name, Vornamen und Wohnort sind angegeben"
      (!surname.isEmpty && !givenNames.isEmpty && !residence.isEmpty),
    .fact "Das korrekte Geburtsdatum ist angegeben" birthRecorded [naturalPartnerSource],
    .fact "Die Angaben betreffen die bezeichnete natürliche Person" p.matchesPartner [naturalPartnerSource]]
  | .entity .. => .bottom
  | .unresolved => .fact "Die Art des Gesellschafters lässt sich noch nicht feststellen" .unknown [naturalPartnerSource]

def PartnerDeclaration.entityDetails (p : PartnerDeclaration) : Guard :=
  match p.details with
  | .entity name legalForm seat required court number => .all [
    .check "Firma oder Name, Rechtsform und Sitz sind angegeben"
      (!name.isEmpty && !legalForm.isEmpty && !seat.isEmpty),
    .fact "Die Angaben betreffen die juristische Person oder rechtsfähige Personengesellschaft"
      p.matchesPartner [entityPartnerSource],
    .any [
      .check "Zuständiges Register und Registernummer sind angegeben" (!court.isEmpty && !number.isEmpty),
      .deny (.fact "Für diesen Gesellschafter sind Registerangaben gesetzlich vorgesehen" required [entityPartnerSource])]]
  | .naturalPerson .. => .bottom
  | .unresolved => .fact "Die Art des Gesellschafters lässt sich noch nicht feststellen" .unknown [entityPartnerSource]

structure Contents where
  companyId : String
  firm : String
  seat : String
  address : String
  addressInEu : Evidence
  partners : List PartnerDeclaration
  representationComplete : Evidence
  assuresNoPriorEntry : Evidence
  deriving Repr

def Contents.concerns (d : Contents) (r : Review) : Guard :=
  .check "Die Anmeldung betrifft dieselbe Gesellschaft" (d.companyId == r.company.business.business.id)

def Contents.statesFirm (d : Contents) (r : Review) : Guard := .all [
  d.concerns r,
  .check "Die Firma der Gesellschaft ist richtig angegeben" (!d.firm.isEmpty && d.firm == r.company.firm)]

def Contents.statesSeat (d : Contents) (r : Review) : Guard := .all [
  d.concerns r,
  .check "Der Sitz der Gesellschaft ist richtig angegeben" (!d.seat.isEmpty && d.seat == r.seat)]

def Contents.statesAddress (d : Contents) (r : Review) : Guard := .all [
  d.concerns r,
  .check "Eine Geschäftsanschrift ist angegeben" (!d.address.isEmpty),
  .fact "Die angegebene Geschäftsanschrift liegt in einem EU-Mitgliedstaat" d.addressInEu [addressSource]]

def Contents.identifiesPartners (d : Contents) (r : Review) : Guard := .all [
  d.concerns r,
  let declared := d.partners.map PartnerDeclaration.partnerId
  let actual := r.company.partners.map GeneralPartnership.Partner.id
  .check "Die Angaben betreffen jeden Gesellschafter genau einmal"
    (declared.length == actual.length && declared.eraseDups.length == declared.length &&
      actual.all declared.contains),
  .all (d.partners.map fun partner => .any [partner.naturalDetails,partner.entityDetails])]

def Contents.statesRepresentation (d : Contents) (r : Review) : Guard := .all [
  d.concerns r,
  .fact "Die Vertretungsbefugnisse der Gesellschafter sind richtig und vollständig angegeben"
    d.representationComplete [authoritySource]]

def Contents.noEarlierEntryAssured (d : Contents) (r : Review) : Guard := .all [
  d.concerns r,
  r.directRoute,
  .fact "Die Anmeldung versichert, dass keine Eintragung im Gesellschafts- oder Partnerschaftsregister besteht"
    d.assuresNoPriorEntry [assuranceSource]]

def Contents.requiredData (d : Contents) (r : Review) : Guard := .all [
  d.statesFirm r, d.statesSeat r, d.statesAddress r, d.identifiesPartners r, d.statesRepresentation r]

structure Applicants where
  signedForPartners : List String
  statusOfSignersProved : Evidence
  companyApplied : Evidence
  deriving Repr

def Applicants.allRequired (a : Applicants) (required : List String) : Guard := .all [
  .check "Die erforderlichen Gesellschafter sind bezeichnet und an der Anmeldung beteiligt"
    (!required.isEmpty && required.all (!·.isEmpty) && required.all a.signedForPartners.contains),
  .fact "Die Erklärung ist den jeweils erforderlichen Gesellschaftern rechtlich zuzurechnen"
    a.statusOfSignersProved [unanimousSource]]

def Review.seatCourt (r : Review) (court : String) : Guard :=
  .check "Das Gericht ist das für den Sitz der Gesellschaft zuständige Registergericht"
    (!r.seat.isEmpty && !r.competentCourt.isEmpty && court == r.competentCourt)

structure DirectApplication where
  contents : Contents
  form : CommercialRegisterFiling.RegisterApplication
  applicants : Applicants
  deriving Repr

def DirectApplication.atSeatCourt (a : DirectApplication) (r : Review) : Guard := .all [
  r.scope venueSource, r.directRoute, a.contents.concerns r,
  r.seatCourt a.form.filing.register.collection.keeper,
  a.form.authenticatedReceiptAt r.company.assessment r.competentCourt]

def DirectApplication.complete (a : DirectApplication) (r : Review) : Guard := .all [
  a.atSeatCourt r,
  a.contents.requiredData r,
  a.contents.noEarlierEntryAssured r,
  a.applicants.allRequired (r.company.partners.map GeneralPartnership.Partner.id)]

structure StatusApplication where
  contents : Contents
  applicants : Applicants
  submittedTo : String
  filedAt : Observation
  electronicPublicFormAccepted : Evidence
  deriving Repr

def StatusApplication.atSourceCourt (a : StatusApplication) (r : Review) : Guard := .all [
  r.scope sourceCourtSource, a.contents.concerns r,
  match r.history with
  | .previous entry => .all [
    entry.matches sourceCourtSource,
    .check "Die Anmeldung wurde bei dem Gericht des bisherigen Registers eingereicht" (a.submittedTo == entry.court)]
  | .noPriorEntry => .bottom
  | .unresolved => .fact "Das bisherige Register ist ungeklärt" .unknown [sourceCourtSource],
  a.filedAt.seen r.company.business.atTime "Die Anmeldung des Statuswechsels ist beim Ausgangsgericht eingegangen"
    [sourceCourtSource],
  .fact "Die beim bisherigen Register erforderliche elektronische und öffentlich beglaubigte Anmeldung liegt dort vor"
    a.electronicPublicFormAccepted [sourceCourtSource],
  a.applicants.allRequired (r.company.partners.map GeneralPartnership.Partner.id)]

structure StatusTransfer where
  application : StatusApplication
  notationEnteredAt : Observation
  notationRecordsOhg : Evidence
  referredAt : Observation
  referredFrom : String
  referredTo : String
  deriving Repr

def ordered (first later : Observation) (source : String) : Guard :=
  match first.when?, later.when? with
  | some a, some b => .check "Die erforderliche Reihenfolge der Registerereignisse ist gewahrt" (a.noLaterThan b)
  | _, _ => .fact "Die Reihenfolge der Registerereignisse ist ungeklärt" .unknown [source]

def StatusTransfer.notation (s : StatusTransfer) (r : Review) : Guard := .all [
  s.application.atSourceCourt r,
  s.notationEnteredAt.seen r.company.business.atTime "Der Statuswechselvermerk ist im bisherigen Register eingetragen"
    [notationSource],
  ordered s.application.filedAt s.notationEnteredAt notationSource,
  .fact "Der Vermerk bezeichnet die Fortsetzung derselben Gesellschaft als OHG" s.notationRecordsOhg [notationSource]]

def StatusTransfer.referral (s : StatusTransfer) (r : Review) : Guard := .all [
  s.notation r,
  .check "Ausgangsgericht und aufnehmendes Gericht stimmen mit dem bisherigen und dem künftigen Register überein"
    (s.referredFrom == s.application.submittedTo),
  r.seatCourt s.referredTo,
  s.referredAt.seen r.company.business.atTime "Das Verfahren wurde an das zuständige Handelsregistergericht abgegeben"
    [transmissionSource],
  ordered s.notationEnteredAt s.referredAt transmissionSource]

def StatusTransfer.readyInOrdinaryCase (s : StatusTransfer) (r : Review) : Guard := .all [
  s.referral r,
  s.application.contents.requiredData r]

structure EntryRecord where
  companyId : String
  court : String
  number : String
  enteredAt : Observation
  formerCourt : String
  formerName : String
  formerNumber : String
  deriving Repr

def EntryRecord.valid (e : EntryRecord) (s : StatusTransfer) (r : Review) : Guard := .all [
  s.readyInOrdinaryCase r,
  r.seatCourt e.court,
  .check "Die Handelsregistereintragung nennt dieselbe Gesellschaft und eine neue Registernummer"
    (e.companyId == r.company.business.business.id && !e.number.isEmpty),
  e.enteredAt.seen r.company.business.atTime "Die Handelsregistereintragung ist erfolgt" [originDetailsSource],
  ordered s.referredAt e.enteredAt originDetailsSource]

def EntryRecord.originDetails (e : EntryRecord) (s : StatusTransfer) (r : Review) : Guard := .all [
  e.valid s r,
  match r.history with
  | .previous entry =>
    .check "Die Eintragung nennt bisheriges Registergericht, bisherigen Namen und bisherige Registernummer"
      (e.formerCourt == entry.court && e.formerName == entry.name && e.formerNumber == entry.number)
  | .noPriorEntry => .bottom
  | .unresolved => .fact "Bisherige Registerdaten sind ungeklärt" .unknown [originDetailsSource]]

def StatusTransfer.conditionNotationComplies (s : StatusTransfer) (r : Review) (e : EntryRecord)
    (conditionalMarker : Evidence) : Guard := .all [
  e.valid s r,
  match s.notationEnteredAt.when?, e.enteredAt.when? with
  | some old, some new =>
    .any [
      .check "Die beteiligten Register haben am selben Tag eingetragen" (old.day == new.day),
      .fact "Die Eintragung im bisherigen Register enthält den Wirksamkeitsvermerk"
        conditionalMarker [procedureSource]]
  | _, _ => .fact "Die Tage der beteiligten Registereintragungen sind ungeklärt" .unknown [procedureSource]]

def StatusTransfer.recordedSourceEntryDate (s : StatusTransfer) (r : Review) (e : EntryRecord)
    (recordedDay : Moment) (updatedAt : Observation) : Guard := .all [
  e.valid s r,
  updatedAt.seen r.company.business.atTime "Der Tag der Eintragung im Handelsregister wurde im bisherigen Register vermerkt"
    [procedureSource],
  ordered e.enteredAt updatedAt procedureSource,
  match e.enteredAt.when? with
  | some time => .check "Im bisherigen Register ist der richtige Tag der neuen Eintragung vermerkt"
      (time.day == recordedDay.day)
  | none => .fact "Tag der Eintragung im Handelsregister ist ungeklärt" .unknown [procedureSource]]

def EntryRecord.notificationDue (e : EntryRecord) (s : StatusTransfer) (r : Review) : Guard :=
  e.valid s r

structure EntryNotification where
  fromCourt : String
  toCourt : String
  companyId : String
  newNumber : String
  reportedDate : Moment
  sent : Observation
  deriving Repr

def EntryNotification.satisfies (n : EntryNotification) (e : EntryRecord) (s : StatusTransfer) (r : Review) : Guard := .all [
  e.notificationDue s r,
  .check "Die Mitteilung geht vom eintragenden an das abgebende Gericht und nennt die neue Registernummer"
    (n.fromCourt == e.court && n.toCourt == s.referredFrom && n.companyId == e.companyId && n.newNumber == e.number),
  n.sent.seen r.company.business.atTime "Mitteilung an das abgebende Gericht wurde abgegeben" [entryNoticeSource],
  ordered e.enteredAt n.sent entryNoticeSource,
  match e.enteredAt.when? with
  | some time => .check "Die Mitteilung nennt den Tag der Handelsregistereintragung" (time.day == n.reportedDate.day)
  | none => .fact "Tag der Handelsregistereintragung ist ungeklärt" .unknown [entryNoticeSource]]

structure Refusal where
  companyId : String
  fromCourt : String
  finalAt : Observation
  deriving Repr

def Refusal.notificationDue (f : Refusal) (s : StatusTransfer) (r : Review) : Guard := .all [
  s.referral r,
  .check "Die Ablehnung betrifft die Eintragung derselben Gesellschaft durch das zuständige Gericht"
    (f.companyId == r.company.business.business.id),
  r.seatCourt f.fromCourt,
  f.finalAt.seen r.company.business.atTime "Die Ablehnung wurde rechtskräftig" [rejectionNoticeSource]]

structure RefusalNotification where
  fromCourt : String
  toCourt : String
  companyId : String
  sent : Observation
  deriving Repr

def RefusalNotification.satisfies (n : RefusalNotification) (f : Refusal) (s : StatusTransfer) (r : Review) : Guard := .all [
  f.notificationDue s r,
  .check "Die Mitteilung über die Ablehnung betrifft dasselbe Verfahren und das abgebende Gericht"
    (n.fromCourt == f.fromCourt && n.toCourt == s.referredFrom && n.companyId == f.companyId),
  n.sent.seen r.company.business.atTime "Die Mitteilung über die rechtskräftige Ablehnung wurde abgegeben"
    [rejectionNoticeSource],
  ordered f.finalAt n.sent rejectionNoticeSource]

def StatusTransfer.removeNotationRequired (s : StatusTransfer) (r : Review) (withdrawn : Observation)
    (refusal : Option Refusal) : Guard := .all [
  s.notation r,
  .any [
    .all [
      withdrawn.seen r.company.business.atTime "Die Anmeldung wurde zurückgenommen" [procedureSource],
      ordered s.application.filedAt withdrawn procedureSource],
    (refusal.map (·.notificationDue s r)).getD .bottom]]

inductive ChangeKind where
  | firm | seat | address | withdrawal | accession | representation
  deriving BEq, Repr

structure Change where
  kind : ChangeKind
  former : String
  current : String
  appliesToCompany : Evidence
  effective : Observation
  deriving Repr

def Change.mustReport (c : Change) (r : Review) : Guard := .all [
  r.scope changesSource,
  r.company.registered changesSource,
  .check "Die geänderte Tatsache ist identifiziert und die Änderung ist tatsächlich erfolgt"
    (c.former != c.current && (
      match c.kind with
      | .withdrawal => !c.former.isEmpty
      | .accession | .firm | .seat | .address | .representation => !c.current.isEmpty)),
  .fact "Die Veränderung betrifft die eingetragene Gesellschaft" c.appliesToCompany [changesSource],
  c.effective.seen r.company.business.atTime "Die Anmeldepflicht auslösende Veränderung ist eingetreten" [changesSource]]

structure DeathDeparture where
  partnerId : String
  deathCausedDeparture : Evidence
  heirsHaveSpecialObstacle : Evidence
  deriving Repr

structure ChangeApplication where
  changes : List Change
  applicants : Applicants
  requiredPartners : List String
  death : Option DeathDeparture
  deriving Repr

def ChangeApplication.hasOnlyAddressChange (a : ChangeApplication) : Bool :=
  !a.changes.isEmpty && a.changes.all (·.kind == .address)

def ChangeApplication.byCompanyForAddressOnly (a : ChangeApplication) (r : Review) : Guard := .all [
  .check "Die Anmeldung betrifft ausschließlich die Geschäftsanschrift" a.hasOnlyAddressChange,
  .all (a.changes.map (·.mustReport r)),
  .fact "Die Anmeldung wird von der Gesellschaft bewirkt" a.applicants.companyApplied [companyOnlySource]]

def ChangeApplication.exemptionForHeirs (a : ChangeApplication) (r : Review) : Guard :=
  match a.death with
  | none => .bottom
  | some departure => .all [
    .any (a.changes.map fun c =>
      .all [.check "Die bezeichnete Person scheidet aus" (c.kind == .withdrawal && c.former == departure.partnerId),
        c.mustReport r]),
    .fact "Das Ausscheiden beruht auf dem Tod dieses Gesellschafters" departure.deathCausedDeparture [withoutHeirsSource],
    .fact "Der Mitwirkung der Erben stehen besondere Hindernisse entgegen"
      departure.heirsHaveSpecialObstacle [withoutHeirsSource]]

def ChangeApplication.byRequiredParticipants (a : ChangeApplication) (r : Review) : Guard := .all [
  .check "Eine oder mehrere konkrete Änderungen sind Gegenstand derselben Anmeldung" (!a.changes.isEmpty),
  .all (a.changes.map (·.mustReport r)),
  .any [
    a.byCompanyForAddressOnly r,
    .all [
      .check "Neben der Geschäftsanschrift ist eine andere Registertatsache Gegenstand der Anmeldung"
        (!a.hasOnlyAddressChange),
      .check "Die Liste der erforderlichen Anmeldenden umfasst die verbleibenden und die von einem Wechsel betroffenen Gesellschafter"
        (r.company.partners.all (fun partner => a.requiredPartners.contains partner.id) &&
          a.changes.all (fun change =>
            match change.kind with
            | .withdrawal => a.requiredPartners.contains change.former
            | .accession => a.requiredPartners.contains change.current
            | _ => true)),
      .any [
        a.applicants.allRequired a.requiredPartners,
        match a.death with
        | some departure => .all [
          a.exemptionForHeirs r,
          a.applicants.allRequired (a.requiredPartners.filter (· != departure.partnerId))]
        | none => .bottom]]]]

end GermanLegalLean.HGB.GeneralPartnershipRegistration
