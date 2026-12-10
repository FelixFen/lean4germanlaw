import GermanLegalLean.Statutes.HGB.DomesticSeatRelocation
import GermanLegalLean.Statutes.HGB.CommercialRegisterFilingCases

namespace GermanLegalLean.HGB.DomesticSeatRelocation.Examples

open BGB (Branch PackageCase)
open BGB.AvoidanceGrounds (Moment)
open CompanyRegister (Assessment)

def review : Assessment :=
  { CommercialRegisterFiling.Examples.review with subject := "Verlegung der Hauptniederlassung oder des Sitzes" }

def oldPlace : RegisterLocation :=
  ⟨"Kiel", "Kiel", CommercialRegister.Examples.official.collection.keeper, "HRA 412", .yes⟩
def newPlace : RegisterLocation := ⟨"Lübeck", "Lübeck", "Amtsgericht Lübeck", "", .yes⟩
def localPlace : RegisterLocation := ⟨"Ort A", "Gemeinde A", oldPlace.court, oldPlace.sheet, .yes⟩
def move : Relocation := ⟨review, "Unternehmen A", .soleTraderMainOffice, oldPlace, newPlace, .yes⟩
def legalPersonMove : Relocation := { move with matter := .legalPersonMainOffice }
def partnershipMove : Relocation := { move with matter := .tradingPartnershipSeat }
def localMove : Relocation := { move with destination := localPlace }
def addressOnly : Relocation := { move with matter := .businessAddressOnly, destination := oldPlace }
def foreignPlace : Relocation := { move with destination := { newPlace with domestic := .no } }
def stockCompanySeat : Relocation := { move with matter := .stockCompanySeat }

def filing : RelocationApplication :=
  ⟨move, CommercialRegisterFiling.Examples.standard, .occurred CommercialRegisterFiling.Examples.filedAt, move.enterprise, .yes⟩
def filedLocally : RelocationApplication := { filing with relocation := localMove }
def wrongCourt : RelocationApplication :=
  { filing with relocation := { move with previous := { oldPlace with court := newPlace.court } } }
def formerRepresentative : RelocationApplication := { filing with actorAuthorised := .no }
def writtenOnly : RelocationApplication := { filing with form := CommercialRegisterFiling.Examples.writtenOnly }

def sentAt : Moment := ⟨date("2026-03-16"), 3600⟩
def arrivedAt : Moment := ⟨date("2026-03-16"), 7200⟩
def checkedAt : Moment := ⟨date("2026-03-17"), 3600⟩
def enteredAt : Moment := ⟨date("2026-03-17"), 7200⟩
def informedAt : Moment := ⟨date("2026-03-17"), 7300⟩
def returnReceivedAt : Moment := ⟨date("2026-03-17"), 7400⟩
def updatedAt : Moment := ⟨date("2026-03-17"), 7600⟩

def forwarding : TransferNotice := {
  application := filing
  noticeId := "Mitteilung 412"
  enterprise := move.enterprise
  sentBy := oldPlace.court
  addressedCourt := newPlace.court
  transmitted := .occurred sentAt
  arrived := .occurred arrivedAt
  exOfficio := .yes
  withoutCulpableDelay := .yes
  oldEntries := ["Eintragung 1", "Eintragung 2"]
  oldDocuments := ["Anmeldung", "Ordnerunterlage 331"]
  conveyedEntries := ["Eintragung 1", "Eintragung 2"]
  conveyedDocuments := ["Anmeldung", "Ordnerunterlage 331"]
  inventoryVerified := .yes
}
def delayedForwarding : TransferNotice := { forwarding with withoutCulpableDelay := .no }
def privateForwarding : TransferNotice := { forwarding with exOfficio := .no }
def misdirectedForwarding : TransferNotice := { forwarding with addressedCourt := "Amtsgericht Flensburg" }
def missingDocument : TransferNotice := { forwarding with conveyedDocuments := ["Anmeldung"] }
def missingOldEntry : TransferNotice := { forwarding with conveyedEntries := ["Eintragung 1"] }
def unprovedInventory : TransferNotice := { forwarding with inventoryVerified := .unknown }
def defectiveFiling : TransferNotice := { forwarding with application := formerRepresentative }

def names : NameReview := ⟨"Anna Seidel Windtechnik", [], .yes⟩
def establishedCompany : LocalFirm := {
  enterprise := "Anderer Betrieb"
  registeredName := names.candidate
  town := newPlace.town
  municipality := newPlace.municipality
  registry := .company
  existsAndRegistered := .yes
  clearlyDistinguished := .no
}
def anotherMunicipality : LocalFirm :=
  { establishedCompany with town := "Ratzeburg", municipality := "Ratzeburg" }
def mappedMunicipality : LocalFirm := { anotherMunicipality with treatedAsSameLocalityByState := .yes }
def sharedPersonalName : LocalFirm := {
  establishedCompany with
  registeredName := "Anna Seidel"
  registry := .commercial
  clearlyDistinguished := .yes
  samePersonalNamesUsed := .yes
  hasDistinguishingAddition := .yes
}
def inadequateAddition : LocalFirm := { sharedPersonalName with hasDistinguishingAddition := .no }

def hearing : CrossDistrictReview := ⟨forwarding, newPlace.court, .occurred checkedAt, .yes, names⟩
def checkedByOldCourt : CrossDistrictReview := { hearing with decidingCourt := oldPlace.court }
def invalidMove : CrossDistrictReview := { hearing with substantivelyValidMove := .no }
def conflictingName : CrossDistrictReview := { hearing with names := { names with comparisons := [establishedCompany] } }
def distantConflict : CrossDistrictReview := { hearing with names := { names with comparisons := [anotherMunicipality] } }
def stateEquivalenceConflict : CrossDistrictReview :=
  { hearing with names := { names with comparisons := [mappedMunicipality] } }
def provedAddition : CrossDistrictReview := { hearing with names := { names with comparisons := [sharedPersonalName] } }
def missingAddition : CrossDistrictReview := { hearing with names := { names with comparisons := [inadequateAddition] } }
def openNames : CrossDistrictReview := { hearing with names := { names with recordsComplete := .unknown } }

def registered : NewCourtEntry :=
  ⟨hearing, "Verlegungseintragung 77", "HRA 277", .occurred enteredAt, .yes, forwarding.conveyedEntries, .no⟩
def noEntry : NewCourtEntry := { registered with entryTime := .absent }
def wrongSheet : NewCourtEntry := { registered with sheet := "" }
def repeatedReview : NewCourtEntry := { registered with reviewedOldEntriesAgain := .yes }
def omittedEntry : NewCourtEntry := { registered with carriedEntries := ["Eintragung 1"] }

def returned : ReturnNotice :=
  ⟨registered, newPlace.court, oldPlace.court, registered.entryId, .occurred informedAt, .occurred returnReceivedAt⟩
def otherReturn : ReturnNotice := { returned with referencedEntry := "Andere Verlegungseintragung" }
def prematurelySent : ReturnNotice := { returned with sent := .occurred checkedAt }

def oldUpdate : OldRegisterUpdate :=
  ⟨returned, oldPlace.court, oldPlace.sheet, registered.sheet, .occurred updatedAt, .yes, .yes, .yes, .yes⟩
def prematureUpdate : OldRegisterUpdate := { oldUpdate with updated := .occurred informedAt }
def noOfficialUpdate : OldRegisterUpdate := { oldUpdate with exOfficio := .no }
def unlinkedUpdate : OldRegisterUpdate := { oldUpdate with crossReferencesBothWays := .no }
def notClosed : OldRegisterUpdate := { oldUpdate with closedUnderSection22 := .no }

def localReview : LocalReview := ⟨filedLocally, oldPlace.court, .occurred checkedAt, .yes, names⟩
def invalidLocal : LocalReview := { localReview with substantivelyValidMove := .no }
def localCollision : LocalReview := {
  localReview with
  names := { names with comparisons := [{ establishedCompany with town := localPlace.town, municipality := localPlace.municipality }] }
}
def localEntry : LocalEntry := ⟨localReview, oldPlace.court, oldPlace.sheet, .occurred enteredAt, .yes⟩
def otherLocalSheet : LocalEntry := { localEntry with sheet := "HRA 999" }

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem formal_application_goes_to_the_previous_court_and_the_attached_register_snapshot_is_complete :
    filing.formallyValid.established ∧ filedLocally.formallyValid.established ∧
    wrongCourt.atPreviousCourt.established false ∧ formerRepresentative.formallyValid.established false ∧
    writtenOnly.formallyValid.established false ∧
    (legalPersonMove.inScope filingSource).established ∧ (partnershipMove.inScope filingSource).established ∧
    (addressOnly.inScope filingSource).established false ∧ (foreignPlace.inScope filingSource).established false ∧
    (stockCompanySeat.inScope filingSource).established false ∧
    forwarding.prompt.established ∧ delayedForwarding.prompt.established false ∧
    privateForwarding.correctRoute.established false ∧ misdirectedForwarding.correctRoute.established false ∧
    defectiveFiling.required.established false ∧
    forwarding.attachmentsComplete.established ∧ missingDocument.attachmentsComplete.established false ∧
    missingOldEntry.attachmentsComplete.established false ∧
    !(unprovedInventory.attachmentsComplete.established || unprovedInventory.attachmentsComplete.established false) := by decide

theorem the_new_court_reviews_the_move_and_local_name_without_reopening_transferred_entries :
    hearing.permitsEntry.established ∧ checkedByOldCourt.performedByNewCourt.established false ∧
    invalidMove.permitsEntry.established false ∧ conflictingName.permitsEntry.established false ∧
    distantConflict.permitsEntry.established ∧ stateEquivalenceConflict.permitsEntry.established false ∧
    provedAddition.permitsEntry.established ∧ missingAddition.permitsEntry.established false ∧
    !(openNames.permitsEntry.established || openNames.permitsEntry.established false) ∧
    registered.entered.established ∧ wrongSheet.entered.established false ∧ noEntry.entered.established false ∧
    registered.carriesForward.established ∧ omittedEntry.carriesForward.established false ∧
    repeatedReview.entered.established ∧ repeatedReview.carriesForward.established false := by decide

theorem the_old_register_updates_only_after_receiving_notice_of_the_actual_new_entry :
    returned.complies.established ∧ otherReturn.complies.established false ∧ prematurelySent.complies.established false ∧
    oldUpdate.complies.established ∧ prematureUpdate.complies.established false ∧
    noOfficialUpdate.complies.established false ∧ unlinkedUpdate.complies.established false ∧
    notClosed.complies.established false := by decide

theorem local_relocation_is_reviewed_and_recorded_on_the_same_sheet :
    localReview.permitsEntry.established ∧ invalidLocal.permitsEntry.established false ∧
    localCollision.permitsEntry.established false ∧ localEntry.complies.established ∧ otherLocalSheet.complies.established false ∧
    ({ forwarding with application := filedLocally } : TransferNotice).required.established false := by decide

private def outcome (source text : String) (guard : Guard) : Branch String :=
  review.finding source [source] text guard

private def row (id text : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"hgb-seat-relocation-" ++ id, text, findings, review.asOf.tick?, [], []⟩

private def one (id text source label : String) (guard : Guard) : PackageCase :=
  row id text [outcome source label guard]

private def applicationCase (id text : String) (f : RelocationApplication) : PackageCase := row id text [
  review.finding "previous-court-receipt" [filingSource] "Die Anmeldung ist beim bisherigen Gericht eingegangen" f.atPreviousCourt,
  review.finding "formally-correct-relocation-application" [filingSource] "Die Anmeldung beim bisherigen Gericht ist formgerecht und befugt erfolgt" f.formallyValid]

private def transferCase (id text : String) (n : TransferNotice) : PackageCase := row id text [
  outcome forwardingSource "Das bisherige Gericht hat dem neuen Gericht unverzüglich von Amts wegen mitgeteilt" n.prompt,
  outcome attachmentsSource "Eintragungen und aufbewahrte Urkunden sind vollständig mitgeteilt" n.attachmentsComplete]

private def reviewCase (id text : String) (r : CrossDistrictReview) : PackageCase := row id text [
  review.finding "review-at-new-register" [newReviewSource] "Das neue Gericht nimmt die Verlegungsprüfung vor" r.performedByNewCourt,
  review.finding "move-and-name-permit-entry" [newReviewSource] "Verlegung und örtliche Firmenunterscheidbarkeit sind ordnungsgemäß" r.permitsEntry]

private def newEntryCase (id text : String) (e : NewCourtEntry) : PackageCase := row id text [
  outcome newEntrySource "Die Verlegung ist auf dem richtigen neuen Registerblatt eingetragen" e.entered,
  outcome carryForwardSource "Die mitgeteilten Eintragungen sind ohne nochmalige Sachprüfung übernommen" e.carriesForward]

def cases : List PackageCase := [
  applicationCase "previous-court" "Der Einzelkaufmann meldet den Umzug beim Gericht der bisherigen Hauptniederlassung an." filing,
  applicationCase "new-court-first" "Die Anmeldung geht zuerst beim Gericht des neuen Orts ein." wrongCourt,
  applicationCase "unauthorised-applicant" "Die Anmeldung beim bisherigen Gericht geht von einer nicht befugten Person ein." formerRepresentative,
  applicationCase "paper-only" "Die Anmeldung wird bloß in Papierform vorgelegt." writtenOnly,
  applicationCase "legal-person" "Die Anmeldung betrifft die Verlegung der Hauptniederlassung einer juristischen Person." { filing with relocation := legalPersonMove },
  applicationCase "trading-partnership" "Eine Handelsgesellschaft meldet die Verlegung ihres Sitzes an." { filing with relocation := partnershipMove },
  applicationCase "address-only" "Die Geschäftsanschrift ändert sich am bisherigen Ort, ohne dass Hauptniederlassung oder Sitz verlegt werden." { filing with relocation := addressOnly },
  applicationCase "outbound" "Das Unternehmen zieht aus Deutschland weg." { filing with relocation := foreignPlace },
  applicationCase "ag-seat" "Die inländische AG meldet eine Sitzverlegung an, für die § 45 AktG die Verfahrensregeln enthält." { filing with relocation := stockCompanySeat },
  transferCase "prompt-transfer" "Das bisherige Registergericht sendet die Verlegungsmitteilung mit vollständigen Unterlagen ohne schuldhaftes Zögern." forwarding,
  transferCase "delay" "Die Verlegungsmitteilung wird schuldhaft verspätet versandt." delayedForwarding,
  transferCase "private-delivery" "Der Antragsteller hat die Nachricht selbst an das neue Gericht geschickt." privateForwarding,
  transferCase "wrong-new-court" "Die Mitteilung geht an ein anderes Registergericht." misdirectedForwarding,
  transferCase "missing-document" "Eine im bisherigen Register aufbewahrte Urkunde fehlt." missingDocument,
  transferCase "omitted-register-entry" "Eine bisherige Eintragung wird bei der Übermittlung ausgelassen." missingOldEntry,
  transferCase "inventory-open" "Die tatsächliche Vollständigkeit des bisherigen Registerbestands ist ungeklärt." unprovedInventory,
  transferCase "formal-defect" "Die nicht befugte Person hat die Verlegung beim bisherigen Gericht angemeldet." defectiveFiling,
  reviewCase "new-court-review" "Das neu zuständige Gericht prüft die ordnungsgemäße Verlegung und die Firmenunterscheidbarkeit." hearing,
  reviewCase "old-court-material-review" "Das bisherige Gericht nimmt nach Bezirkswechsel die materielle Prüfung anstelle des neuen Gerichts vor." checkedByOldCourt,
  reviewCase "material-defect" "Die Verlegung erweist sich materiell als nicht ordnungsgemäß." invalidMove,
  reviewCase "company-registry-conflict" "Eine Firma im örtlichen Gesellschaftsregister ist identisch." conflictingName,
  reviewCase "distant-firm" "Die identische Firma liegt in einer anderen Gemeinde ohne Gleichstellungsregelung." distantConflict,
  reviewCase "equivalent-municipalities" "Eine Landesregel stellt den Nachbarort für diese Prüfung gleich." stateEquivalenceConflict,
  reviewCase "distinctive-addition" "Der namensgleiche Einzelkaufmann wählt einen deutlich unterscheidenden Zusatz." provedAddition,
  reviewCase "inadequate-addition" "Bei Namensgleichheit fehlt der erforderliche unterscheidende Zusatz." missingAddition,
  reviewCase "names-open" "Die Vollständigkeit der örtlichen Registerrecherche ist noch ungeklärt." openNames,
  newEntryCase "registered" "Das neue Gericht trägt die Verlegung ein und übernimmt die mitgeteilten Eintragungen." registered,
  newEntryCase "no-entry" "Die Verlegung wurde geprüft, aber noch nicht im neuen Gericht eingetragen." noEntry,
  newEntryCase "unidentified-sheet" "Ein neues Registerblatt ist für die Eintragung nicht nachgewiesen." wrongSheet,
  newEntryCase "old-entries-reexamined" "Das neue Gericht trägt die Verlegung ein, prüft aber die übernommenen Altangaben erneut." repeatedReview,
  newEntryCase "old-entry-omitted" "Eine mitgeteilte bisherige Eintragung fehlt im neuen Blatt." omittedEntry,
  one "return-received" "Das neue Gericht teilt dem bisherigen Gericht die konkrete Eintragung mit." notifySource "Die Eintragung ist dem zuständigen bisherigen Gericht mitgeteilt" returned.complies,
  one "wrong-return" "Die Nachricht verweist auf eine andere Eintragung." notifySource "Die Eintragung ist dem zuständigen bisherigen Gericht mitgeteilt" otherReturn.complies,
  one "return-before-entry" "Die Rücknachricht wurde vor der Eintragung versandt." notifySource "Die Eintragung ist dem zuständigen bisherigen Gericht mitgeteilt" prematurelySent.complies,
  one "old-sheet-updated" "Das alte Gericht vermerkt die Verlegung nach Zugang von Amts wegen und die Blätter sind wechselseitig verknüpft." oldEntrySource "Die erforderlichen Eintragungen im bisherigen Register sind veranlasst" oldUpdate.complies,
  one "early-old-update" "Das alte Gericht ändert sein Blatt vor Eingang der Nachricht." oldEntrySource "Die erforderlichen Eintragungen im bisherigen Register sind veranlasst" prematureUpdate.complies,
  one "without-official-update" "Der Vermerk wurde nicht von Amts wegen veranlasst." oldEntrySource "Die erforderlichen Eintragungen im bisherigen Register sind veranlasst" noOfficialUpdate.complies,
  one "unlinked-registers" "Die beiden Registerblätter verweisen nicht wechselseitig aufeinander." oldEntrySource "Die erforderlichen Eintragungen im bisherigen Register sind veranlasst" unlinkedUpdate.complies,
  one "old-sheet-open" "Das bisherige Blatt bleibt bei erfolgter Verlegung als offen gekennzeichnet." oldEntrySource "Die erforderlichen Eintragungen im bisherigen Register sind veranlasst" notClosed.complies,
  one "local-review" "Der neue Ort liegt im selben Bezirk. Die Verlegung und die Firmenunterscheidbarkeit sind ordnungsgemäß." localReviewSource "Die Prüfung des bisherigen Gerichts trägt die Eintragung" localReview.permitsEntry,
  one "local-material-defect" "Die Verlegung im Bezirk weist einen materiellen Mangel auf." localReviewSource "Die Prüfung des bisherigen Gerichts trägt die Eintragung" invalidLocal.permitsEntry,
  one "local-name-conflict" "Am neuen Ort innerhalb des Bezirks besteht eine identische eingetragene Firma." localReviewSource "Die Prüfung des bisherigen Gerichts trägt die Eintragung" localCollision.permitsEntry,
  one "local-entry" "Dasselbe Gericht trägt die Verlegung auf dem bisherigen Blatt ein." localEntrySource "Die Verlegung ist im bisherigen Register eingetragen" localEntry.complies,
  one "local-entry-wrong-sheet" "Die Verlegung innerhalb des Gerichtsbezirks wurde auf einem anderen Registerblatt vermerkt." localEntrySource "Die Verlegung ist im bisherigen Register eingetragen" otherLocalSheet.complies
]

end GermanLegalLean.HGB.DomesticSeatRelocation.Examples

namespace GermanLegalLean.HGB.DomesticSeatRelocation

def package : BGB.Package :=
  ⟨"domestic-seat-relocation", "Inländische Verlegung einer Hauptniederlassung oder eines Sitzes nach § 13h HGB", Examples.cases⟩

end GermanLegalLean.HGB.DomesticSeatRelocation
