import GermanLegalLean.Statutes.HGB.OrderInstrumentFormalities
import GermanLegalLean.Statutes.HGB.CommercialOrderInstrumentCases

namespace GermanLegalLean.HGB.OrderInstrumentFormalities
namespace Examples

def document := CommercialOrderInstrument.Examples.shippingDocument
def endorsement : Endorsement := ⟨"Mina",.named "Lena",.front,.yes,.no,false,.yes⟩
def blank : Endorsement := ⟨"Mina",.blank,.reverse,.yes,.yes,false,.yes⟩
def successor : Endorsement := ⟨"Lena",.named "Sven",.attachedSheet,.yes,.no,false,.yes⟩
def holding : Holding := ⟨document,"Mina",[endorsement,successor],"Sven",.yes,.yes,.yes,.no,.no⟩
def blankHolding : Holding := { holding with endorsements := [blank] }
def proceeding : Proceeding := ⟨document,.lost,.yes,.yes,.yes,.yes,.yes⟩

theorem form_and_blank_options_are_separate :
    (endorsement.form document).established ∧ (blank.form document).established ∧
    ({ blank with placement := .front }.form document).established false ∧
    (blankHolding.blankAction .deliverWithoutEndorsement).established ∧
    (holding.blankAction .fillOwnName).established false := by decide

theorem legitimation_uses_apparent_chain_and_protects_good_faith_holder :
    holding.legitimated.established ∧ holding.chainCheckRequired.established ∧
    holding.returnRequired.established false ∧ holding.signatureAuthenticationExcused.established ∧
    ({ holding with endorsements := [blank, successor] }.legitimated).established ∧
    ({ holding with endorsements := [successor] }.legitimated).established false ∧
    ({ holding with acquiredInBadFaith := .yes }.returnRequired).established := by decide

theorem provisional_payment_requires_the_open_proceeding_and_security :
    proceeding.cancellable.established ∧ proceeding.provisionalPerformance.established ∧
    ({ proceeding with casualty := .stillAvailable }.cancellable).established false ∧
    ({ proceeding with publicNoticeOpened := .no }.provisionalPerformance).established false ∧
    ({ proceeding with securityUntilCancellation := .no }.provisionalPerformance).established false := by decide

private def row (id text : String) (e : Endorsement := blank) (h : Holding := holding)
    (p : Proceeding := proceeding) (action : BlankAction := .deliverWithoutEndorsement)
    (blankClaim : Holding := blankHolding) : BGB.PackageCase :=
  let check := h.instrument.assessment
  ⟨"hgb-order-instrument-formalities-" ++ id,text,[
    check.finding formSource [formSource] "Das Indossament erfüllt die entsprechende Formregel" (e.form h.instrument),
    check.finding blankSource [blankSource] "Der Besitzer darf beim Blankoindossament wie bezeichnet verfügen"
      (blankClaim.blankAction action),
    check.finding holderSource [holderSource] "Der Besitzer ist durch eine ununterbrochene Indossamentenkette legitimiert" h.legitimated,
    check.finding reviewSource [reviewSource] "Der leistende Schuldner muss die Ordnungsmäßigkeit der Reihe prüfen" h.chainCheckRequired,
    check.finding "genuine-signature-check-excused" [reviewSource]
      "Der leistende Schuldner ist nicht zur Prüfung der Echtheit der Unterschriften der Indossanten verpflichtet"
      h.signatureAuthenticationExcused,
    check.finding returnSource [returnSource] "Der formal legitimierte Erwerber muss die abhandengekommene Urkunde herausgeben"
      h.returnRequired,
    p.instrument.assessment.finding cancellationSource [cancellationSource] "Die Urkunde unterliegt dem Aufgebotsverfahren" p.cancellable,
    p.instrument.assessment.finding provisionalSource [provisionalSource] "Leistung kann im laufenden Aufgebotsverfahren verlangt werden"
      p.provisionalPerformance],check.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "blank-delivery" "Bei Blankoindossament darf der Inhaber die Urkunde ohne weiteres Indossament weitergeben.",
  row "named" "Das Indossament auf der Vorderseite benennt den Empfänger." (e := endorsement),
  row "bare-front" "Auf der Vorderseite steht allein die Unterschrift ohne Empfänger." (e := { blank with placement := .front }),
  row "detached" "Das Blatt mit dem Indossament ist mit der Urkunde nicht verbunden." (e := { endorsement with placement := .detachedSheet }),
  row "signature-open" "Die Unterschrift des Indossanten ist ungeklärt." (e := { endorsement with signed := .unknown }),
  row "fill-own" "Der Inhaber setzt seinen eigenen Namen in das Blankoindossament ein." (action := .fillOwnName),
  row "fill-other" "Der Inhaber füllt das Blankoindossament mit dem Namen eines anderen aus." (action := .fillAnotherName),
  row "endorse-named" "Der Inhaber indossiert nach dem Blankoindossament an eine benannte Person weiter." (action := .endorseNamed),
  row "endorse-blank" "Der Inhaber indossiert nach dem Blankoindossament blanko weiter." (action := .endorseBlank),
  row "blank-struck" "Ein ausgestrichenes Blankoindossament erlaubt keine Weitergabe nach dem Blankoregime."
    (blankClaim := { blankHolding with endorsements := [{ blank with crossedOut := true }], holder := "Mina" }),
  row "blank-broken-chain" "Ein Blankoindossament in einer unterbrochenen Kette begründet für den Inhaber keine Verfügung nach dem Blankoregime."
    (blankClaim := { blankHolding with endorsements := [{ blank with maker := "Toni" }] }),
  row "blank-possession-open" "Es ist ungeklärt, ob der Inhaber die blanko indossierte Urkunde in Händen hat."
    (blankClaim := { blankHolding with possession := .unknown }),
  row "blank-middle" "Es folgt ein weiteres Indossament auf das Blankoindossament."
    (h := { holding with endorsements := [blank,successor] }),
  row "blank-final" "Die Kette endet auf einer Blankounterschrift." (h := { holding with endorsements := [blank] }),
  row "unsigned-appearance" "Die eingereichte Reihe enthält einen äußerlich erkennbar nicht unterzeichneten Eintrag."
    (h := { holding with endorsements := [{ endorsement with signatureApparent := .no },successor] }),
  row "apparent-signature-open" "Ob der Eintrag äußerlich eine Unterschrift trägt, ist ungeklärt."
    (h := { holding with endorsements := [{ endorsement with signatureApparent := .unknown },successor] }),
  row "broken-chain" "Ein Zwischenglied in der Indossamentenreihe fehlt." (h := { holding with endorsements := [successor] }),
  row "struck-mark" "Bei der Prüfung bleibt das ausgestrichene Indossament unberücksichtigt."
    (h := { holding with endorsements := [{ successor with crossedOut := true },endorsement,successor] }),
  row "no-possession" "Der beanspruchende Inhaber hat die Urkunde nicht in Händen." (h := { holding with possession := .no }),
  row "possession-open" "Es ist ungeklärt, ob der Inhaber die Urkunde in Händen hat." (h := { holding with possession := .unknown }),
  row "no-payment" "Der Schuldner leistet auf die vorgelegte Urkunde nicht." (h := { holding with payingDebtor := .no }),
  row "payment-open" "Die Leistung des Schuldners steht noch nicht fest." (h := { holding with payingDebtor := .unknown }),
  row "bad-faith" "Der formal legitimierte neue Inhaber erwarb das abhandengekommene Papier bösgläubig."
    (h := { holding with acquiredInBadFaith := .yes }),
  row "gross-negligence" "Beim Erwerb des abhandengekommenen Papiers traf den neuen Inhaber grobe Fahrlässigkeit."
    (h := { holding with grossNegligenceOnAcquisition := .yes }),
  row "negligence-open" "Der gutgläubige Erwerb ist belegt. Grobe Fahrlässigkeit bleibt ungeklärt."
    (h := { holding with grossNegligenceOnAcquisition := .unknown }),
  row "destroyed" "Die Urkunde ist vernichtet." (p := { proceeding with casualty := .destroyed }),
  row "available" "Die Urkunde ist verfügbar." (p := { proceeding with casualty := .stillAvailable }),
  row "casualty-open" "Der Verbleib der Urkunde ist ungeklärt." (p := { proceeding with casualty := .unresolved }),
  row "not-opened" "Das Aufgebotsverfahren wurde noch nicht eingeleitet." (p := { proceeding with publicNoticeOpened := .no }),
  row "no-security" "Der Berechtigte hat keine Sicherheit bis zur Kraftloserklärung bestellt."
    (p := { proceeding with securityUntilCancellation := .no }),
  row "security-open" "Die Sicherheitsleistung ist ungeklärt." (p := { proceeding with securityUntilCancellation := .unknown })
]
end Examples

def package : BGB.Package :=
  ⟨"order-instrument-formalities","Wechselrechtliche Verweisungen und Aufgebot nach § 365 HGB",Examples.cases⟩

end GermanLegalLean.HGB.OrderInstrumentFormalities
