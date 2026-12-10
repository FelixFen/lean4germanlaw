import GermanLegalLean.Statutes.HGB.CommercialRegisterFiling

namespace GermanLegalLean.HGB.DomesticSeatRelocation

open BGB.AvoidanceGrounds (Moment Observation)
open CompanyRegister (Assessment)

abbrev filingSource := "hgb.13h.1.1.file-with-previous-court"
abbrev forwardingSource := "hgb.13h.2.1.previous-court-forwards-promptly"
abbrev attachmentsSource := "hgb.13h.2.2.transfer-entries-and-documents"
abbrev newReviewSource := "hgb.13h.2.3.new-court-checks-substantive-move-and-name"
abbrev newEntrySource := "hgb.13h.2.4.enter-relocation-at-new-court"
abbrev carryForwardSource := "hgb.13h.2.4.carry-forward-entries-without-review"
abbrev notifySource := "hgb.13h.2.5.tell-previous-court-of-new-entry"
abbrev oldEntrySource := "hgb.13h.2.6.previous-court-makes-necessary-entries"
abbrev localReviewSource := "hgb.13h.3.1.same-court-checks-move-and-name"
abbrev localEntrySource := "hgb.13h.3.2.enter-relocation-within-district"

def currentNameRulesStart : Moment := ⟨date("2024-01-01"), 0⟩

inductive RelocationMatter where
  | soleTraderMainOffice | legalPersonMainOffice | tradingPartnershipSeat
  | stockCompanySeat | businessAddressOnly | branchOnly | other | unresolved
  deriving Repr

structure RegisterLocation where
  town : String
  municipality : String
  court : String
  sheet : String
  domestic : Evidence := .unknown
  deriving Repr

def RegisterLocation.complete (l : RegisterLocation) : Bool :=
  !l.town.isEmpty && !l.municipality.isEmpty && !l.court.isEmpty

structure Relocation where
  assessment : Assessment
  enterprise : String
  matter : RelocationMatter
  previous : RegisterLocation
  destination : RegisterLocation
  locationBasisProved : Evidence := .unknown
  deriving Repr

def Relocation.inScope (r : Relocation) (source : String) : Guard := .all [
  r.assessment.scope source,
  .check "Die geprüfte Fassung einschließlich des Gesellschaftsregisters gilt"
    (currentNameRulesStart.noLaterThan r.assessment.asOf),
  .check "Unternehmen, bisheriger Ort und neuer Ort mit den zuständigen Registergerichten sind bezeichnet"
    (!r.enterprise.isEmpty && r.previous.complete && !r.previous.sheet.isEmpty && r.destination.complete),
  .check "Die Verlegung hat einen anderen Ort zum Gegenstand"
    (r.previous.town != r.destination.town || r.previous.municipality != r.destination.municipality),
  .fact "Bisherige Hauptniederlassung oder bisheriger Sitz befinden sich im Inland" r.previous.domestic [source],
  .fact "Neue Hauptniederlassung oder neuer Sitz befinden sich im Inland" r.destination.domestic [source],
  .fact "Orte und Verlegungsgrundlage gehören zu diesem Unternehmen" r.locationBasisProved [source],
  match r.matter with
  | .soleTraderMainOffice | .legalPersonMainOffice | .tradingPartnershipSeat => .top
  | .unresolved => .fact "Rechtsform und Art der Verlegung" .unknown [source]
  | _ => .bottom]

def Relocation.crossesDistrict (r : Relocation) (source : String) : Guard := .all [
  r.inScope source,
  .check "Das bisherige und das neue Registergericht sind verschieden" (r.previous.court != r.destination.court)]

def Relocation.withinDistrict (r : Relocation) (source : String) : Guard := .all [
  r.inScope source,
  .check "Der neue Ort liegt im Bezirk desselben Registergerichts" (r.previous.court == r.destination.court)]

structure RelocationApplication where
  relocation : Relocation
  form : CommercialRegisterFiling.RegisterApplication
  courtReceived : Observation
  movingEnterprise : String
  actorAuthorised : Evidence := .unknown
  deriving Repr

def RelocationApplication.atPreviousCourt (a : RelocationApplication) : Guard := .all [
  a.relocation.inScope filingSource,
  .check "Die Anmeldung betrifft das Unternehmen und ist an das bisherige Registergericht gerichtet"
    (a.movingEnterprise == a.relocation.enterprise &&
      a.form.filing.register.collection.keeper == a.relocation.previous.court),
  a.courtReceived.seen a.relocation.assessment.asOf "Anmeldung beim bisherigen Gericht eingegangen" [filingSource],
  match a.courtReceived.when? with
  | some received => .check "Die Anmeldung liegt im Geltungszeitraum der geprüften Fassung"
      (currentNameRulesStart.noLaterThan received)
  | none => .fact "Zeitpunkt des gerichtlichen Eingangs" .unknown [filingSource]]

def RelocationApplication.formallyValid (a : RelocationApplication) : Guard := .all [
  a.atPreviousCourt, a.form.electronic, a.form.authenticated,
  .fact "Die Anmeldung stammt von den nach dem einschlägigen Recht zur Anmeldung befugten Personen"
    a.actorAuthorised [filingSource],
  match a.courtReceived.when?, a.form.filing.acted.when? with
  | some received, some submitted => .check "Der § 12-Nachweis gehört zum selben gerichtlichen Eingang"
      (submitted.noLaterThan received && received.noLaterThan submitted)
  | _, _ => .fact "Zugang der konkret belegten elektronischen Anmeldung" .unknown [filingSource]]

inductive RegistryKind where
  | commercial | cooperative | company | partnership | association | other | unresolved
  deriving Repr

def RegistryKind.relevant (k : RegistryKind) (source : String) : Guard :=
  match k with
  | .commercial | .cooperative | .company | .partnership | .association => .top
  | .other => .bottom
  | .unresolved => .fact "Art des Registers der Vergleichsfirma" .unknown [source]

structure LocalFirm where
  enterprise : String
  registeredName : String
  town : String
  municipality : String
  registry : RegistryKind
  existsAndRegistered : Evidence := .unknown
  treatedAsSameLocalityByState : Evidence := .no
  clearlyDistinguished : Evidence := .unknown
  samePersonalNamesUsed : Evidence := .no
  hasDistinguishingAddition : Evidence := .unknown
  deriving Repr

def LocalFirm.relevantTo (e : LocalFirm) (r : Relocation) (source : String) : Guard := .all [
  .check "Die Vergleichsfirma gehört einem anderen Unternehmen" (!e.enterprise.isEmpty && e.enterprise != r.enterprise),
  e.registry.relevant source,
  .fact "Die Vergleichsfirma besteht und ist bereits im einschlägigen Register eingetragen"
    e.existsAndRegistered [source],
  .any [
    .check "Die Firmen liegen am selben Ort oder in derselben Gemeinde"
      (e.town == r.destination.town || e.municipality == r.destination.municipality),
    .fact "Die Landesregel stellt den benachbarten Ort oder die Gemeinde gleich" e.treatedAsSameLocalityByState [source]]]

def LocalFirm.allowsName (e : LocalFirm) (r : Relocation) (candidate source : String) : Guard :=
  let difference := .all [
    .check "Zutreffend verglichene Firma und gewählte Firma sind verschieden"
      (!e.registeredName.isEmpty && e.registeredName != candidate),
    .fact "Die gewählte Firma unterscheidet sich deutlich von der Vergleichsfirma"
      e.clearlyDistinguished [source],
    match r.matter with
    | .soleTraderMainOffice => .any [
      .deny (.fact "Beide Kaufleute verwenden dieselben Vor- und Familiennamen als Firma"
        e.samePersonalNamesUsed [source]),
      .fact "Bei gleichen Personennamen enthält die neue Firma einen deutlich unterscheidenden Zusatz"
        e.hasDistinguishingAddition [source]]
    | _ => .top]
  .any [.deny (e.relevantTo r source), difference]

structure NameReview where
  candidate : String
  comparisons : List LocalFirm
  recordsComplete : Evidence := .unknown
  deriving Repr

def NameReview.complies (n : NameReview) (r : Relocation) (source : String) : Guard := .all [
  .check "Die am neuen Ort zu führende Firma ist bezeichnet" (!n.candidate.isEmpty),
  .fact "Relevante bestehende Firmen der örtlichen Register sind vollständig ermittelt"
    n.recordsComplete [source],
  .all (n.comparisons.map (fun entry => entry.allowsName r n.candidate source))]

structure TransferNotice where
  application : RelocationApplication
  noticeId : String
  enterprise : String
  sentBy : String
  addressedCourt : String
  transmitted : Observation
  arrived : Observation
  exOfficio : Evidence := .unknown
  withoutCulpableDelay : Evidence := .unknown
  oldEntries : List String
  oldDocuments : List String
  conveyedEntries : List String
  conveyedDocuments : List String
  inventoryVerified : Evidence := .unknown
  deriving Repr

def TransferNotice.required (n : TransferNotice) : Guard := .all [
  n.application.formallyValid, n.application.relocation.crossesDistrict forwardingSource]

def TransferNotice.correctRoute (n : TransferNotice) : Guard :=
  let r := n.application.relocation
  .all [
    n.required,
    .check "Mitteilung betrifft die Verlegung dieses Unternehmens an das zuständige neue Gericht"
      (!n.noticeId.isEmpty && n.enterprise == r.enterprise &&
        n.sentBy == r.previous.court && n.addressedCourt == r.destination.court),
    .fact "Das bisherige Gericht hat die Mitteilung von Amts wegen veranlasst" n.exOfficio [forwardingSource],
    n.transmitted.seen r.assessment.asOf "Verlegungsmitteilung des bisherigen Gerichts versandt" [forwardingSource],
    match n.application.courtReceived.when?, n.transmitted.when? with
    | some received, some forwarded => .check "Mitteilung folgt auf den Zugang der Anmeldung"
        (received.noLaterThan forwarded)
    | _, _ => .fact "Ablauf von Eingang der Anmeldung und Versendung" .unknown [forwardingSource]]

def TransferNotice.prompt (n : TransferNotice) : Guard := .all [
  n.correctRoute, .fact "Die Mitteilung erfolgt ohne schuldhaftes Zögern"
    n.withoutCulpableDelay [forwardingSource]]

def TransferNotice.attachmentsComplete (n : TransferNotice) : Guard := .all [
  n.correctRoute,
  .fact "Registerbestand und beim bisherigen Gericht aufbewahrte Urkunden gehören genau zum bisherigen Registerblatt"
    n.inventoryVerified [attachmentsSource],
  .check "Alle bisherigen Eintragungen und aufbewahrten Urkunden sind mitgeteilt"
    (!n.oldEntries.isEmpty && n.oldEntries.all (fun e => !e.isEmpty && n.conveyedEntries.contains e) &&
      n.conveyedEntries.all n.oldEntries.contains &&
      n.oldDocuments.all (fun d => !d.isEmpty && n.conveyedDocuments.contains d) &&
      n.conveyedDocuments.all n.oldDocuments.contains)]

def TransferNotice.receivedAtNewCourt (n : TransferNotice) (source : String) : Guard := .all [
  n.correctRoute,
  n.arrived.seen n.application.relocation.assessment.asOf "Mitteilung beim neuen Gericht eingegangen" [source],
  match n.transmitted.when?, n.arrived.when? with
  | some sent, some arrived => .check "Zugang beim neuen Gericht folgt auf den Versand" (sent.noLaterThan arrived)
  | _, _ => .fact "Zeitfolge von Versand und gerichtlichem Zugang" .unknown [source]]

structure CrossDistrictReview where
  notice : TransferNotice
  decidingCourt : String
  considered : Observation
  substantivelyValidMove : Evidence := .unknown
  names : NameReview
  deriving Repr

def CrossDistrictReview.performedByNewCourt (r : CrossDistrictReview) : Guard := .all [
  r.notice.receivedAtNewCourt newReviewSource,
  .check "Das neu zuständige Gericht prüft die Verlegung" (r.decidingCourt == r.notice.application.relocation.destination.court),
  r.considered.seen r.notice.application.relocation.assessment.asOf "Prüfung der Verlegung beim neuen Gericht" [newReviewSource],
  match r.notice.arrived.when?, r.considered.when? with
  | some received, some considered => .check "Prüfung erfolgt nach Eingang der Verlegungsmitteilung"
      (received.noLaterThan considered)
  | _, _ => .fact "Eingang der Mitteilung und Zeitpunkt der materiellen Prüfung" .unknown [newReviewSource]]

def CrossDistrictReview.permitsEntry (r : CrossDistrictReview) : Guard := .all [
  r.performedByNewCourt,
  .fact "Die Voraussetzungen der Verlegung sind nach dem auf die Rechtsform anwendbaren Recht erfüllt"
    r.substantivelyValidMove [newReviewSource],
  r.names.complies r.notice.application.relocation newReviewSource]

structure NewCourtEntry where
  review : CrossDistrictReview
  entryId : String
  sheet : String
  entryTime : Observation
  unchangedSubject : Evidence := .unknown
  carriedEntries : List String
  reviewedOldEntriesAgain : Evidence := .unknown
  deriving Repr

def NewCourtEntry.entered (e : NewCourtEntry) : Guard :=
  let r := e.review.notice.application.relocation
  .all [
    e.review.permitsEntry,
    .check "Die Verlegung ist auf dem richtigen neuen Registerblatt bezeichnet"
      (!e.entryId.isEmpty && !e.sheet.isEmpty &&
        (r.destination.sheet.isEmpty || e.sheet == r.destination.sheet)),
    .fact "Die Verlegungseintragung betrifft dasselbe Unternehmen" e.unchangedSubject [newEntrySource],
    e.entryTime.seen r.assessment.asOf "Verlegung im neuen Handelsregister eingetragen" [newEntrySource],
    match e.review.considered.when?, e.entryTime.when? with
    | some reviewed, some entered => .check "Eintragung folgt auf die Prüfung" (reviewed.noLaterThan entered)
    | _, _ => .fact "Eintragungszeitpunkt nach der materiellen Prüfung" .unknown [newEntrySource]]

def NewCourtEntry.carriesForward (e : NewCourtEntry) : Guard := .all [
  e.entered, e.review.notice.attachmentsComplete,
  .check "Die übernommenen Eintragungen entsprechen den tatsächlich mitgeteilten Eintragungen"
    (e.carriedEntries == e.review.notice.conveyedEntries),
  .deny (.fact "Die bisher mitgeteilten Eintragungen sind einer weiteren Sachprüfung unterzogen worden"
    e.reviewedOldEntriesAgain [carryForwardSource])]

structure ReturnNotice where
  entry : NewCourtEntry
  sentBy : String
  addressedCourt : String
  referencedEntry : String
  sent : Observation
  received : Observation
  deriving Repr

def ReturnNotice.complies (n : ReturnNotice) : Guard :=
  let r := n.entry.review.notice.application.relocation
  .all [
    n.entry.entered,
    .check "Das neue Gericht meldet genau seine Verlegungseintragung an das bisherige Registergericht"
      (n.sentBy == r.destination.court && n.addressedCourt == r.previous.court &&
        n.referencedEntry == n.entry.entryId),
    n.sent.seen r.assessment.asOf "Nachricht an das bisherige Gericht versandt" [notifySource],
    n.received.seen r.assessment.asOf "Nachricht beim bisherigen Gericht eingegangen" [notifySource],
    match n.entry.entryTime.when?, n.sent.when?, n.received.when? with
    | some entry, some sent, some received => .check "Eintragung geht der Nachricht voraus, Versand geht Zugang voraus"
        (entry.noLaterThan sent && sent.noLaterThan received)
    | _, _, _ => .fact "Zeitfolge von Eintragung, Versand und Eingang beim bisherigen Gericht" .unknown [notifySource]]

structure OldRegisterUpdate where
  notice : ReturnNotice
  actingCourt : String
  oldSheet : String
  newSheetReferenced : String
  updated : Observation
  exOfficio : Evidence := .unknown
  locationAndLegalRelationsRecorded : Evidence := .unknown
  crossReferencesBothWays : Evidence := .unknown
  closedUnderSection22 : Evidence := .unknown
  deriving Repr

def OldRegisterUpdate.complies (u : OldRegisterUpdate) : Guard :=
  let r := u.notice.entry.review.notice.application.relocation
  .all [
    u.notice.complies,
    .check "Das bisherige Gericht vermerkt die Verlegung auf seinem bisherigen Blatt mit Verweis auf das neue Blatt"
      (u.actingCourt == r.previous.court && u.oldSheet == r.previous.sheet &&
        u.newSheetReferenced == u.notice.entry.sheet),
    .fact "Das bisherige Gericht handelt von Amts wegen" u.exOfficio [oldEntrySource],
    .fact "Die Verlegung steht in Spalte 2 und in der Spalte Rechtsverhältnisse"
      u.locationAndLegalRelationsRecorded [oldEntrySource],
    .fact "Bisheriges und neues Registerblatt verweisen in beide Richtungen aufeinander"
      u.crossReferencesBothWays [oldEntrySource],
    .fact "Das bisherige Registerblatt ist entsprechend § 22 HRV als geschlossen gekennzeichnet"
      u.closedUnderSection22 [oldEntrySource],
    u.updated.seen r.assessment.asOf "Verlegung auf dem bisherigen Blatt vermerkt" [oldEntrySource],
    match u.notice.received.when?, u.updated.when? with
    | some received, some updated => .check "Vermerk folgt dem Eingang der Nachricht beim bisherigen Gericht"
        (received.noLaterThan updated)
    | _, _ => .fact "Zeitverhältnis zwischen Benachrichtigung und Änderung des alten Registerblatts" .unknown [oldEntrySource]]

structure LocalReview where
  application : RelocationApplication
  decidingCourt : String
  considered : Observation
  substantivelyValidMove : Evidence := .unknown
  names : NameReview
  deriving Repr

def LocalReview.permitsEntry (s : LocalReview) : Guard :=
  let r := s.application.relocation
  .all [
    s.application.formallyValid, r.withinDistrict localReviewSource,
    .check "Das bisherige Gericht ist auch für den neuen Ort zuständig" (s.decidingCourt == r.previous.court),
    s.considered.seen r.assessment.asOf "Prüfung der Verlegung innerhalb des Gerichtsbezirks" [localReviewSource],
    (match s.application.courtReceived.when?, s.considered.when? with
     | some received, some considered => .check "Prüfung folgt auf Anmeldung" (received.noLaterThan considered)
     | _, _ => .fact "Zeitfolge von Anmeldung und gerichtlicher Prüfung" .unknown [localReviewSource]),
    .fact "Die Verlegung ist nach dem einschlägigen Recht ordnungsgemäß" s.substantivelyValidMove [localReviewSource],
    s.names.complies r localReviewSource]

structure LocalEntry where
  review : LocalReview
  court : String
  sheet : String
  entered : Observation
  sameEnterprise : Evidence := .unknown
  deriving Repr

def LocalEntry.complies (e : LocalEntry) : Guard :=
  let r := e.review.application.relocation
  .all [
    e.review.permitsEntry,
    .check "Gericht und fortgeführtes Registerblatt entsprechen der im Bezirk verbliebenen Hauptniederlassung oder dem Sitz"
      (e.court == r.previous.court && e.sheet == r.previous.sheet &&
        (r.destination.sheet.isEmpty || e.sheet == r.destination.sheet)),
    .fact "Eintragung betrifft dieselbe Verlegung" e.sameEnterprise [localEntrySource],
    e.entered.seen r.assessment.asOf "Verlegung im Register des bisherigen Gerichts eingetragen" [localEntrySource],
    match e.review.considered.when?, e.entered.when? with
    | some reviewed, some entered => .check "Eintragung folgt der gerichtlichen Prüfung" (reviewed.noLaterThan entered)
    | _, _ => .fact "Prüfungs- und Eintragungszeitpunkt innerhalb des Gerichtsbezirks" .unknown [localEntrySource]]

end GermanLegalLean.HGB.DomesticSeatRelocation
