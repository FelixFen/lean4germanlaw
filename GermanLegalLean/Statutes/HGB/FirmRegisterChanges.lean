import GermanLegalLean.Statutes.HGB.InitialFirmRegistration

namespace GermanLegalLean.HGB.FirmRegisterChanges

open BGB.AvoidanceGrounds (Moment Observation)

abbrev nameSource := "hgb.31.1.1.report-firm-name-change"
abbrev holderSource := "hgb.31.1.1.report-firm-holder-change"
abbrev placeSource := "hgb.31.1.1.report-relocation"
abbrev addressSource := "hgb.31.1.1.report-domestic-address-change"
abbrev cessationSource := "hgb.31.2.1.report-firm-cessation"
abbrev courtSource := "hgb.31.2.2.court-records-cessation-if-coercion-unavailable"

inductive Field where
  | firm | holder | place | domesticAddress
  deriving BEq, Repr

def Field.source : Field → String
  | .firm => nameSource
  | .holder => holderSource
  | .place => placeSource
  | .domesticAddress => addressSource

structure RegisteredFacts where
  firm : String
  holder : String
  place : String
  domesticAddress : String
  deriving BEq, Repr

def RegisteredFacts.value (facts : RegisteredFacts) : Field → String
  | .firm => facts.firm
  | .holder => facts.holder
  | .place => facts.place
  | .domesticAddress => facts.domesticAddress

inductive Event where
  | changed (current : RegisteredFacts) (addressDomestic : Evidence)
  | ceased
  | unresolved
  deriving Repr

structure Review where
  assessment : CompanyRegister.Assessment
  registerSheet : String
  competentCourt : String
  previous : RegisteredFacts
  event : Event
  effective : Observation
  legallyEffective : Evidence
  previouslyRegistered : Evidence
  alreadyUpdated : Observation
  deriving Repr

def Review.scope (r : Review) (source : String) : Guard := .all [
  r.assessment.scope source,
  .check "Die bisherige Registereintragung und das zuständige Gericht sind bezeichnet"
    (!r.registerSheet.isEmpty && !r.competentCourt.isEmpty && !r.previous.firm.isEmpty),
  r.effective.seen r.assessment.asOf "Das Ereignis ist bis zum Prüfzeitpunkt wirksam geworden" [source],
  .fact "Das Ereignis ist rechtlich wirksam und betrifft die bezeichnete Firma" r.legallyEffective [source]]

def Review.changeDuty (r : Review) (field : Field) : Guard := .all [
  r.scope field.source,
  match r.event with
  | .changed current addressDomestic => .all [
    .check "Die eintragungspflichtige Angabe hat sich geändert"
      (!((current.value field).isEmpty) && current.value field != r.previous.value field),
    match field with
    | .domesticAddress => .fact "Die geänderte Geschäftsanschrift liegt im Inland" addressDomestic [field.source]
    | _ => .top]
  | .ceased => .bottom
  | .unresolved => .fact "Eine Änderung der betreffenden Registertatsache ist festgestellt" .unknown [field.source]]

def Review.cessationDuty (r : Review) : Guard := .all [
  r.scope cessationSource,
  match r.event with
  | .ceased => .top
  | .changed _ _ => .bottom
  | .unresolved => .fact "Das Erlöschen der Firma ist festgestellt" .unknown [cessationSource]]

structure UpdateApplication where
  sheet : String
  form : CommercialRegisterFiling.RegisterApplication
  reportedChanges : List (Field × String)
  reportsCessation : Bool
  applicantAuthorised : Evidence
  deriving Repr

def UpdateApplication.validAt (a : UpdateApplication) (r : Review) (source : String) : Guard := .all [
  .check "Die Anmeldung betrifft das konkrete Registerblatt" (a.sheet == r.registerSheet),
  .fact "Die Anmeldung geht auf die hierfür zuständige Person zurück" a.applicantAuthorised [source],
  a.form.authenticatedReceiptAt r.assessment r.competentCourt]

def UpdateApplication.reportsChange (a : UpdateApplication) (r : Review) (field : Field) : Guard := .all [
  r.changeDuty field,
  a.validAt r field.source,
  match r.event with
  | .changed current _ => .check "Die Anmeldung nennt die richtige geänderte Angabe"
    (a.reportedChanges.filter (fun entry => entry.1 == field) == [(field,current.value field)])
  | _ => .bottom]

def UpdateApplication.reportsExtinction (a : UpdateApplication) (r : Review) : Guard := .all [
  r.cessationDuty,
  a.validAt r cessationSource,
  .check "Die Anmeldung benennt das Erlöschen der Firma" a.reportsCessation]

structure CoercionResult where
  sheet : String
  court : String
  applicationCannotBeObtained : Evidence
  deriving Repr

def Review.exOfficioCessation (r : Review) (result : CoercionResult) : Guard := .all [
  r.cessationDuty,
  .fact "Die erloschene Firma ist im bezeichneten Register eingetragen" r.previouslyRegistered [courtSource],
  .deny (r.alreadyUpdated.seen r.assessment.asOf "Das Erlöschen ist bereits eingetragen" [courtSource]),
  .check "Der Zwangsweg betrifft die Anmeldung des Erlöschens dieser Firma beim zuständigen Gericht"
    (result.sheet == r.registerSheet && result.court == r.competentCourt),
  .fact "Die Anmeldung lässt sich auf dem Zwangsweg des § 14 HGB von den Verpflichteten nicht erlangen"
    result.applicationCannotBeObtained [courtSource]]

inductive ObjectionStatus where
  | noneFiled
  | finalRejection (becameFinal : Observation)
  | pending | unresolved
  deriving Repr

structure DeletionProcedure where
  sheet : String
  noticeEffective : Evidence
  objectionDeadline : Moment
  objection : ObjectionStatus
  deriving Repr

def DeletionProcedure.canEnter (p : DeletionProcedure) (r : Review) (result : CoercionResult) : Guard := .all [
  r.exOfficioCessation result,
  .check "Das Löschungsverfahren betrifft genau diese Registereintragung" (p.sheet == r.registerSheet),
  .fact "Benachrichtigung oder Bekanntmachung mit angemessener Widerspruchsfrist ist wirksam"
    p.noticeEffective [courtSource],
  match p.objection with
  | .noneFiled => .check "Die Widerspruchsfrist ist verstrichen" (!r.assessment.asOf.noLaterThan p.objectionDeadline)
  | .finalRejection becameFinal =>
    becameFinal.seen r.assessment.asOf "Die Zurückweisung des Widerspruchs ist rechtskräftig" [courtSource]
  | .pending => .bottom
  | .unresolved => .fact "Widerspruch gegen die Löschung oder Rechtskraft der Zurückweisung ist ungeklärt"
    .unknown [courtSource]]

end GermanLegalLean.HGB.FirmRegisterChanges
