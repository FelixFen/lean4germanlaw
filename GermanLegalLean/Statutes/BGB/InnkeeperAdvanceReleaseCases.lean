import GermanLegalLean.Statutes.BGB.InnkeeperAdvanceRelease
import GermanLegalLean.Statutes.BGB.InnkeeperLiabilityCases

namespace GermanLegalLean.BGB.InnkeeperAdvanceReleaseCases

open InnkeeperAdvanceRelease InnkeeperLiability InnkeeperRemedies InnkeeperLiabilityCases

def document : Form.Facts := {declarations := .single {actualDocument := .yes, handwrittenNameSignature := .yes}}

def message : Form.Facts := {
  declarations := .single {
    actualDocument := .no
    handwrittenNameSignature := .no
    certifiedPaperSignature := .no
    certifiedPaperMark := .no
    actualElectronicDocument := .yes
    addedName := .yes
    ownQualifiedSignature := .no
    certifiedQualifiedSignature := .no
    certifiedHandwrittenElectronicSignature := .no
    certifiedHandwrittenElectronicMark := .no
  }
  electronicReplacementExcluded := .no
  jointNotarialRecording := .no
  judicialSettlement := .no
}

def signedElectronically : Form.Facts := {message with declarations := .single {
  actualElectronicDocument := .yes, addedName := .yes, ownQualifiedSignature := .yes}}

def declaration := atTime "Eigene Erklärung des Gastes zum Voraus-Erlass" 85
def formEvidence (facts : Form.Facts) : GuestWriting := ⟨booking,declaration,booking.guest,facts,.yes⟩

def release : AdvanceRelease := {
  stay := booking
  property := bag.ref
  declaration := declaration
  agreement := atTime "Konkrete Einigung zwischen Eike und Nila" 90
  guestWhoDeclared := booking.guest
  agreementWithInnkeeper := booking.innkeeper
  validlyAgreedApartFromMandatoryLimit := .yes
  coversThisLossUnderTheAgreement := .yes
  declarationForm := formEvidence document
  declarationContainsOnlyTheRelease := .yes
  terms := .waiveStatutoryExcess
}

def ordinaryCase : Review := {
  waiver := release
  liability := {missing with cents := .found 250000}
  object := bag
  stay := stay
  bringing := inside
  excluded := excusedNone
  vehicles := outOfVehicle
  grounds := faultOnly
  price := rate
  knowledge := knowledge
  notice := .reported report .yes
  degreeOfFault := ⟨bag.ref, missing.lossId, booking.innkeeper, .ordinaryNegligence, .yes⟩
}

def cashWithRefusal : Review := {ordinaryCase with object := money, grounds := rejectionOnly}
def cashWithoutRefusal : Review := {ordinaryCase with object := money}
def custodyWithoutFault : Review := {ordinaryCase with
  grounds := acceptanceOnly
  degreeOfFault := {ordinaryCase.degreeOfFault with degree := .unknown, otherQualifiedCausesRuledOut := .unknown}}
def grossNegligence : Review := {ordinaryCase with degreeOfFault := {ordinaryCase.degreeOfFault with degree := .grossNegligence}}
def intent : Review := {ordinaryCase with degreeOfFault := {ordinaryCase.degreeOfFault with degree := .intent}}
def unqualified : Review := {ordinaryCase with waiver := {release with declarationForm := formEvidence message}}
def foreignForm : Review := {ordinaryCase with waiver := {release with declarationForm :=
  {formEvidence document with declaration := atTime "Unterschrift unter ein anderes Schriftstück" 85}}}
def disputedForm : Review := {ordinaryCase with waiver := {release with declarationForm :=
  {formEvidence document with declaration := {declaration with established := .no}}}}
def combined : Review := {ordinaryCase with waiver := {release with declarationContainsOnlyTheRelease := .no}}
def unknownDegree : Review := {ordinaryCase with degreeOfFault := {ordinaryCase.degreeOfFault with degree := .unknown}}
def furtherFaultOpen : Review := {ordinaryCase with degreeOfFault := {ordinaryCase.degreeOfFault with otherQualifiedCausesRuledOut := .unknown}}
def unknownRefusal : Review := {ordinaryCase with grounds := {faultOnly with refusals := .unknown}}
def laterAgreement : Review := {ordinaryCase with waiver := {release with agreement := atTime "Erlass erst nach Verlust" 190}}

set_option maxRecDepth 22000
set_option maxHeartbeats 90000000

theorem the_ordinary_and_special_caps_bound_the_amount_that_can_be_waived :
    (ordinaryCase.underlying (amountIs 250000)).established ∧
    (ordinaryCase.excessAboveCap (amountIs 130000)).established ∧
    (ordinaryCase.remainingAfterAdvance (amountIs 120000)).established ∧
    (ordinaryCase.remainingAfterAdvance (amountIs 119999)).established false ∧
    (cashWithoutRefusal.remainingAfterAdvance (amountIs 80000)).established ∧
    (cashWithoutRefusal.remainingAfterAdvance (amountIs 79999)).established false := by decide +kernel

theorem causal_gross_fault_and_wrongful_refusal_protect_distinct_full_amounts :
    (grossNegligence.remainingAfterAdvance (amountIs 250000)).established ∧
    (intent.remainingAfterAdvance (amountIs 250000)).established ∧
    (cashWithRefusal.remainingAfterAdvance (amountIs 250000)).established ∧
    (custodyWithoutFault.remainingAfterAdvance (amountIs 120000)).established ∧
    unclassified (unknownDegree.remainingAfterAdvance (amountIs 120000)) ∧
    unclassified (furtherFaultOpen.remainingAfterAdvance (amountIs 120000)) ∧
    unclassified (unknownRefusal.remainingAfterAdvance (amountIs 120000)) := by decide +kernel

theorem a_formal_waiver_only_binds_when_the_required_guest_document_is_separate :
    release.writing.established ∧
    ({release with declarationForm := formEvidence signedElectronically}.writing).established ∧
    unclassified foreignForm.waiver.writing ∧
    unclassified (disputedForm.remainingAfterAdvance (amountIs 120000)) ∧
    (unqualified.waiver.writing).established false ∧
    (unqualified.remainingAfterAdvance (amountIs 250000)).established ∧
    combined.waiver.exclusiveContent.established false ∧
    (combined.remainingAfterAdvance (amountIs 250000)).established ∧
    unclassified ({ordinaryCase with waiver := {release with declarationContainsOnlyTheRelease := .unknown}}.remainingAfterAdvance (amountIs 120000)) := by decide +kernel

theorem the_prior_contract_and_partial_scope_are_necessary_only_for_a_reduction :
    (laterAgreement.remainingAfterAdvance (amountIs 250000)).established ∧
    ({ordinaryCase with waiver := {release with terms := .retain 150000}}.remainingAfterAdvance (amountIs 150000)).established ∧
    ({ordinaryCase with waiver := {release with terms := .retain 60000 .yes}}.remainingAfterAdvance (amountIs 120000)).established ∧
    ({ordinaryCase with waiver := {release with terms := .retain 60000 .no}}.remainingAfterAdvance (amountIs 250000)).established ∧
    unclassified ({ordinaryCase with waiver := {release with terms := .retain 60000}}.remainingAfterAdvance (amountIs 120000)) ∧
    ({foreignForm with waiver := {foreignForm.waiver with terms := .retain 300000}}.remainingAfterAdvance (amountIs 250000)).established ∧
    ({unknownDegree with liability := {unknownDegree.liability with cents := .found 42000}}.remainingAfterAdvance (amountIs 42000)).established := by decide +kernel

private def claim (id text : String) (sources : List String) (guard : Guard) : Branch String :=
  ⟨id, sources, missing.lossId, text, guard, none⟩

private def case (id description : String) (results : List (Branch String)) : PackageCase :=
  ⟨id, description, results, some stay.asOf, [], []⟩

def cases : List PackageCase := [
  case "702a-BETRAG-OBERHALB-DER-GRENZE" "Nach einem einfach fahrlässig verursachten Schaden werden 2.500 Euro geschuldet. Der Tagespreis von 12 Euro begrenzt den vorab nicht abdingbaren Betrag. Im Vergleich betrifft derselbe Schaden Bargeld." [
    claim "oberhalb-1300" "Der Betrag oberhalb des maßgeblichen Höchstbetrags sind 1.300 Euro." [limitSource,generalCapSource]
      (ordinaryCase.excessAboveCap (amountIs 130000)),
    claim "rest-1200" "Der eigenständige schriftliche Erlass der Mehrhaftung belässt einen Anspruch von 1.200 Euro." [limitSource,writingSource,exclusiveContentSource]
      (ordinaryCase.remainingAfterAdvance (amountIs 120000)),
    claim "ein-cent-unter-grenze" "Die Vorausvereinbarung verringert den gesetzlichen Restanspruch auf 1.199,99 Euro." [limitSource]
      (ordinaryCase.remainingAfterAdvance (amountIs 119999)),
    claim "bargeldgrenze" "Nach dem Voraus-Erlass des überschießenden Schadens für Bargeld verbleiben 800 Euro." [limitSource,valueCapSource]
      (cashWithoutRefusal.remainingAfterAdvance (amountIs 80000))],
  case "702a-QUALIFIZIERTES-VERSCHULDEN" "Bei demselben Verlust von 2.500 Euro werden grobe Fahrlässigkeit, Vorsatz und eine offene Schuldform getrennt betrachtet." [
    claim "grobe-fahrlaessigkeit" "Bei konkret grob fahrlässiger Verursachung bleibt der Anspruch von 2.500 Euro bestehen."
      [qualifiedFaultSource] (grossNegligence.remainingAfterAdvance (amountIs 250000)),
    claim "vorsatz" "Vorsatz erlaubt eine Minderung auf den gewöhnlichen Höchstbetrag von 1.200 Euro."
      [qualifiedFaultSource] (intent.remainingAfterAdvance (amountIs 120000)),
    claim "fehlende-einordnung" "Der Betrag lässt sich trotz unbekannter Schuldform auf 1.200 Euro senken."
      [qualifiedFaultSource] (unknownDegree.remainingAfterAdvance (amountIs 120000)),
    claim "weitere-ursache-offen" "Der bekannte einfach fahrlässige Beitrag genügt für die Reduktion, obwohl ein weiterer qualifizierter Beitrag noch ungeprüft ist."
      [qualifiedFaultSource] (furtherFaultOpen.remainingAfterAdvance (amountIs 120000))],
  case "702a-ABLEHNUNG-DER-VERWAHRUNG" "Der Gast hat Bargeld zur Aufbewahrung angeboten. Der Gastwirt lehnt das konkrete Angebot ab. Der Vergleich enthält eine ungeklärte Ablehnungsakte bei ansonsten feststehender Haftung." [
    claim "unrechtmaessig-abgelehnt" "Die festgestellte unrechtmäßige Ablehnung schützt die vollen 2.500 Euro."
      [refusedCustodySource,refusalSource] (cashWithRefusal.remainingAfterAdvance (amountIs 250000)),
    claim "keine-reduktion-trotz-unrechtmaessiger-ablehnung" "Trotz nachgewiesener unrechtmäßiger Ablehnung sinkt der Anspruch auf 800 Euro."
      [refusedCustodySource] (cashWithRefusal.remainingAfterAdvance (amountIs 80000)),
    claim "tatsaechlich-angenommen" "Bei tatsächlich angenommener Verwahrung und ausgeschlossenem Verschulden kann der Erlass den Anspruch oberhalb von 1.200 Euro erfassen."
      [refusedCustodySource,qualifiedFaultSource,limitSource,acceptedSource] (custodyWithoutFault.remainingAfterAdvance (amountIs 120000)),
    claim "ablehnung-offen" "Die ungeklärte Ablehnung steht einem sicher auf 1.200 Euro gesenkten Anspruch nicht im Wege."
      [refusedCustodySource] (unknownRefusal.remainingAfterAdvance (amountIs 120000))],
  case "702a-SCHRIFTLICHE-ERKLAERUNG" "Geprüft werden eine unterschriebene Urkunde, eine einfache Nachricht und die qualifiziert signierte Erklärung. Bei der letzten Variante ist ein Ausschluss der elektronischen Ersetzung für diese Erklärung verneint." [
    claim "papier" "Die eigene handschriftlich unterschriebene Erklärung genügt der Schriftform." [writingSource] release.writing,
    claim "einfache-mail" "Die einfache Nachricht ohne qualifizierte elektronische Signatur erfüllt die geforderte Form." [writingSource]
      unqualified.waiver.writing,
    claim "qualifiziert-signiert" "Die qualifiziert signierte Erklärung erfüllt im geprüften Rahmen die ersetzte Schriftform." [writingSource]
      ({release with declarationForm := formEvidence signedElectronically}.writing),
    claim "fremde-urkunde" "Die Unterschrift unter einer fremden Erklärung belegt die Schriftform dieser Erklärung." [writingSource]
      foreignForm.waiver.writing,
    claim "widerspruch-zur-erteilung" "Trotz gegensätzlicher Befunde zur Erteilung derselben Erklärung ist die Minderung auf 1.200 Euro belegt." [writingSource]
      (disputedForm.remainingAfterAdvance (amountIs 120000)),
    claim "fehlende-form-erhaelt-anspruch" "Der Formmangel lässt die 2.500 Euro bestehen." [writingSource]
      (unqualified.remainingAfterAdvance (amountIs 250000))],
  case "702a-KEINE-ANDEREN-BESTIMMUNGEN" "Ein ansonsten formwirksames Schriftstück enthält zusätzlich Bestimmungen zum Aufenthalt. Im Vergleich bleibt der vollständige Inhalt der Erklärung ungeklärt." [
    claim "saubere-erklaerung" "Die einzelne Erklärung enthält ausschließlich den Erlass." [exclusiveContentSource] release.exclusiveContent,
    claim "gekoppelte-bestimmung" "Das Dokument mit weiteren Bestimmungen senkt den Anspruch auf 1.200 Euro." [exclusiveContentSource]
      (combined.remainingAfterAdvance (amountIs 120000)),
    claim "inhalt-offen" "Auch bei offenem Inhalt der Erklärung ist die Herabsetzung auf 1.200 Euro belegt." [exclusiveContentSource]
      ({ordinaryCase with waiver := {release with declarationContainsOnlyTheRelease := .unknown}}.remainingAfterAdvance (amountIs 120000))],
  case "702a-GEMISCHTE-KLAUSEL-UND-ZEIT" "Ein Erlass oberhalb von 600 Euro greift in die geschützte Haftung ein. Geprüft werden die festgestellte Teilwirksamkeit, ihr Ausschluss und die erst nach dem Schaden getroffene Vereinbarung." [
    claim "separierbarer-teil" "Bei festgestellter Teilwirksamkeit bleibt die gesetzliche Haftung bis 1.200 Euro erhalten." [limitSource]
      ({ordinaryCase with waiver := {release with terms := .retain 60000 .yes}}.remainingAfterAdvance (amountIs 120000)),
    claim "nicht-teilwirksam" "Bei gesondert ausgeschlossener Teilwirksamkeit bleibt der Betrag von 2.500 Euro erhalten." [limitSource]
      ({ordinaryCase with waiver := {release with terms := .retain 60000 .no}}.remainingAfterAdvance (amountIs 250000)),
    claim "erst-nach-verlust" "Ein tatsächlich späterer Erlassvertrag wirkt als Voraus-Erlass und senkt den Betrag auf 1.200 Euro." [limitSource]
      (laterAgreement.remainingAfterAdvance (amountIs 120000))]
]

def package : Package := ⟨"innkeeper-advance-release", "Voraus-Erlass der Haftung des Gastwirts", cases⟩

end GermanLegalLean.BGB.InnkeeperAdvanceReleaseCases
