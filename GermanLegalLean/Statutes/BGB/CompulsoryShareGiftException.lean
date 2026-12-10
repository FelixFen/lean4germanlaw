import GermanLegalLean.Statutes.BGB.CompulsoryShareGiftSupplement

namespace GermanLegalLean.BGB.CompulsoryShareGiftException

open CompulsoryShareBasics (fact gap emit)
open CompulsoryShareGiftSupplement (EstateAssessment Position Exception)
open GiftAgreementAndForm (GiftRef)

abbrev moralSource := "bgb.2330.1.moral-duty-gift-is-outside-sections-2325-through-2329"
abbrev decencySource := "bgb.2330.1.gift-observing-decency-is-outside-sections-2325-through-2329"

inductive Rule where
  | giftSupplement | retainedEstateSupplement | ownGiftCredit | supplementRefusal | doneeRecovery
  | ordinaryCompulsoryShare | other
  deriving BEq, Repr

def Rule.covered : Rule → Bool
  | .giftSupplement | .retainedEstateSupplement | .ownGiftCredit | .supplementRefusal | .doneeRecovery => true
  | _ => false

def Rule.label : Rule → String
  | .giftSupplement => "§ 2325"
  | .retainedEstateSupplement => "§ 2326"
  | .ownGiftCredit => "§ 2327"
  | .supplementRefusal => "§ 2328"
  | .doneeRecovery => "§ 2329"
  | .ordinaryCompulsoryShare => "§ 2303"
  | .other => "anderer Anwendungsbereich"

structure Assessment where
  gift : GiftRef
  exactGiftScope : String
  appliesToTheWholeSpecifiedTransfer : Evidence := .unknown
  actualFulfilmentOfMoralDuty : Evidence := .unknown
  actualComplianceWithConsiderationOfDecency : Evidence := .unknown
  deriving Repr

structure Review where
  estate : EstateAssessment
  position : Position
  assessment : Assessment
  deriving Repr

def Review.bound (r : Review) (src : String) : Guard := .all [r.position.gift.formationByOpening r.estate,
  .check "Der Ausnahmebefund betrifft dieselbe bewirkte Schenkung und einen bezeichneten rechtlich erfassten Ausschnitt"
    (r.assessment.gift == r.position.gift.ref && !r.assessment.exactGiftScope.isEmpty),
  fact src "Die Prüfung von Pflicht und Anstand erfasst die konkret bezeichnete Zuwendung in ihrem hier beanspruchten Umfang"
    r.assessment.appliesToTheWholeSpecifiedTransfer]

private def combineEvidence (earlier added : Evidence) : Evidence := match earlier,added with
  | .disputed,_ | _,.disputed | .yes,.no | .no,.yes => .disputed
  | .unknown,new => new
  | old,_ => old

private def previousMoral : Exception → Evidence
  | .ordinary .yes => .no
  | .moralDuty e => e
  | _ => .unknown

private def previousDecency : Exception → Evidence
  | .ordinary .yes => .no
  | .considerationOfDecency e => e
  | _ => .unknown

def Review.moralEvidence (r : Review) : Evidence :=
  combineEvidence (previousMoral r.position.gift.exception) r.assessment.actualFulfilmentOfMoralDuty

def Review.decencyEvidence (r : Review) : Evidence :=
  combineEvidence (previousDecency r.position.gift.exception) r.assessment.actualComplianceWithConsiderationOfDecency

private def previousGeneralFinding : Exception → Evidence
  | .ordinary .no => .yes
  | .ordinary .disputed | .disputed => .disputed
  | _ => .unknown

def Review.moral (r : Review) : Guard := .all [r.bound moralSource,
  fact moralSource "Die konkrete bewirkte Schenkung entsprach der festgestellten sittlichen Pflicht" r.moralEvidence]

def Review.decency (r : Review) : Guard := .all [r.bound decencySource,
  fact decencySource "Die bewirkte Schenkung entsprach der konkret festgestellten, auf den Anstand zu nehmenden Rücksicht"
    r.decencyEvidence]

def Review.exclusionEvidence (r : Review) : Evidence :=
  let specific := match r.moralEvidence,r.decencyEvidence with
    | .yes,_ | _,.yes => .yes
    | .disputed,_ | _,.disputed => .disputed
    | .no,.no => .no
    | _,_ => .unknown
  combineEvidence (previousGeneralFinding r.position.gift.exception) specific

def Review.evidenceAgrees (r : Review) : Guard :=
  .all [r.bound moralSource,
    if [r.moralEvidence,r.decencyEvidence,r.exclusionEvidence].contains .disputed then
      fact moralSource "Für mindestens einen konkret zugeordneten Ausnahmebefund liegen widersprüchliche Feststellungen vor" .disputed
    else .top]

def Review.excludes (r : Review) (rule : Rule) : Guard := .all [
  .check "Die geprüfte Rechtsfolge liegt im ausdrücklich genannten Bereich der §§ 2325 bis 2329" rule.covered,
  r.bound moralSource,
  fact moralSource "Mindestens eine gesetzliche Ausnahme greift unabhängig von der Höhe des Zurechnungsanteils" r.exclusionEvidence]

def Review.classification (r : Review) : Exception :=
  if !(r.bound moralSource).established then r.position.gift.exception
  else match r.exclusionEvidence with
  | .yes => if r.moralEvidence == .yes then .moralDuty .yes
      else if r.decencyEvidence == .yes then .considerationOfDecency .yes
      else .ordinary .no
  | .no => .ordinary .yes
  | .disputed => .disputed
  | .unknown => r.position.gift.exception

def Review.updated (r : Review) : Position :=
  {r.position with gift.exception := r.classification}

def Review.findings (r : Review) (tested : Rule) : List (Branch String) :=
  let subject := r.position.gift.ref.transaction ++ " · " ++ r.position.gift.ref.subject ++ " · " ++
    r.assessment.exactGiftScope ++ " · " ++ tested.label
  let t := r.estate.death.tick?
  let inScope := Guard.check "Geprüfte Vorschrift gehört zum ausdrücklich ausgenommenen Bereich" tested.covered
  [emit "2330-gift-for-a-concrete-moral-duty-is-excluded" subject
    "Diese bewirkte Schenkung entsprach der festgestellten sittlichen Pflicht und ist für die bezeichnete Ergänzungsregel ausgenommen."
    moralSource (.all [r.moral,inScope]) t,
   emit "2330-gift-for-an-identified-consideration-of-decency-is-excluded" subject
    "Diese bewirkte Schenkung entsprach der festgestellten Rücksicht auf den Anstand und ist für die bezeichnete Ergänzungsregel ausgenommen."
    decencySource (.all [r.decency,inScope]) t,
   emit "2330-input-evidence-for-the-same-exception-disagrees" subject
    "Mindestens ein konkreter Ausnahmebefund ist widersprüchlich erfasst. Ein rechtlich bejahter anderer Ausnahmegrund bleibt eigenständig sichtbar."
    moralSource (if r.evidenceAgrees.gaps.any (·.evidence == .disputed) then .all [r.evidenceAgrees,inScope] else .bottom) t]

namespace Examples

open CompulsoryShareGiftSupplement.Examples (estate fresh evaluation)

private def original : Position := {fresh with gift.exception := .unknown}
private def moral : Review := ⟨estate,original,⟨original.gift.ref,"Genau der geprüfte wirtschaftliche Ausschnitt",.yes,.yes,.no⟩⟩
private def decency : Review := {
  moral with
  assessment.actualFulfilmentOfMoralDuty := .no
  assessment.actualComplianceWithConsiderationOfDecency := .yes }
private def ordinary : Review := {moral with assessment.actualFulfilmentOfMoralDuty := .no}
private def incomplete : Review := {moral with assessment.actualFulfilmentOfMoralDuty := .unknown}
private def inconsistent : Review := {moral with position := fresh}
private def earlierExclusion : Review := {
  incomplete with position.gift.exception := .moralDuty .yes,assessment.actualComplianceWithConsiderationOfDecency := .unknown }
private def deniedReason : Review := {moral with position.gift.exception := .moralDuty .no}
private def stillDecency : Review := {decency with position.gift.exception := .moralDuty .yes}
private def genericPriorException : Review := {ordinary with position.gift.exception := .ordinary .no}
private def unallocated : Review := {moral with position.gift.attributed := .unknown}
private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

set_option maxHeartbeats 47000000
set_option maxRecDepth 16000

theorem either_positive_ground_covers_the_named_provisions_and_forwards_zero_to_the_valuation :
    (moral.excludes .giftSupplement).established && (moral.excludes .retainedEstateSupplement).established &&
    (moral.excludes .ownGiftCredit).established && (moral.excludes .supplementRefusal).established &&
    (decency.excludes .doneeRecovery).established &&
    moral.updated.amount estate == some 0 && decency.updated.amount estate == some 0 &&
    (moral.excludes .ordinaryCompulsoryShare).established false := by decide

theorem proved_absence_and_incomplete_or_contested_evidence_receive_distinct_results :
    (ordinary.excludes .giftSupplement).established false && ordinary.updated.amount estate == some 400000 &&
    openGuard (incomplete.excludes .giftSupplement) && incomplete.updated.amount estate == none &&
    disputed (inconsistent.excludes .giftSupplement) && inconsistent.updated.amount estate == none &&
    (moral.excludes .other).established false := by decide

theorem existing_and_independent_exception_evidence_is_preserved_at_the_correct_scope :
    (earlierExclusion.excludes .giftSupplement).established && earlierExclusion.updated.amount estate == some 0 &&
    disputed (deniedReason.excludes .giftSupplement) &&
    disputed stillDecency.evidenceAgrees && (stillDecency.excludes .doneeRecovery).established &&
    stillDecency.updated.amount estate == some 0 && disputed (genericPriorException.excludes .giftSupplement) &&
    genericPriorException.updated.amount estate == none &&
    (unallocated.excludes .giftSupplement).established && unallocated.updated.amount estate == none := by decide

private def row (id description : String) (r : Review) (rule : Rule) : PackageCase :=
  ⟨"CPGE-" ++ id,description,r.findings rule,evaluation.tick?,[],
    ["Die konkret zugesprochene rechtliche Beurteilung gilt für genau dieselbe Schenkung und ihren identifizierten Vermögensumfang."]⟩

def cases : List PackageCase := [
  row "MORAL-DUTY-EXCLUDES-SUPPLEMENT" "Die Schenkung im genau bezeichneten Ausschnitt entspricht nach einem eigenen rechtlichen Befund tatsächlich einer sittlichen Pflicht."
    moral .giftSupplement,
  row "DECENCY-EXCLUDES-DONEE-RECOVERY" "Die konkrete Schenkung entspricht einer festgestellten Rücksicht auf den Anstand. Geprüft wird dieselbe Schenkung für eine Herausgabeforderung."
    decency .doneeRecovery,
  row "ONLY-THE-STATED-RULES" "Dieselbe Schenkung wird im Ausgangsmodell des gewöhnlichen Pflichtteils geprüft. Die ausdrücklich aufgezählten Ergänzungsnormen sind von diesem Prüfgegenstand verschieden."
    moral .ordinaryCompulsoryShare,
  row "NEITHER-GROUND-APPLIES" "Beide Ausnahmegründe sind für die zugeordnete Schenkung rechtlich geprüft und ausgeschlossen."
    ordinary .giftSupplement,
  row "UNRESOLVED-MORAL-QUALIFICATION" "Die konkrete Zuwendung ist festgestellt. Ob sie unter einer rechtlich erheblichen sittlichen Pflicht erfolgte, bleibt offen."
    incomplete .giftSupplement,
  row "SAME-TRANSFER-WITH-CONTRADICTORY-QUALIFICATION" "Für genau diese Schenkung gilt eine sittliche Pflicht als bestätigt, während eine andere abgeschlossene Akte jede gesetzliche Ausnahme ausschließt."
    inconsistent .giftSupplement,
  row "PRIOR-EXCEPTION-REMAINS-WITHOUT-ADDITIONAL-EVIDENCE" "Die konkret belegte sittliche Pflicht bleibt bei einer neuen Erhebung mit beiden Fragen offen als frühere Feststellung erhalten."
    earlierExclusion .giftSupplement,
  row "CONFLICT-ON-MORAL-DUTY-AND-INDEPENDENT-DECENCY" "Die konkret bezeichnete sittliche Pflicht ist streitig. Die unabhängig davon festgestellte Rücksicht auf den Anstand wird getrennt berücksichtigt."
    stillDecency .doneeRecovery,
  row "EXCEPTION-INDEPENDENT-OF-ATTRIBUTION-SHARE" "Die rechtlich maßgebliche sittliche Pflicht ist bestätigt. Der für einen bestimmten Nachlass zuzurechnende Anteil ist noch zu ermitteln."
    unallocated .giftSupplement]

end Examples

def package : Package := ⟨"compulsory-share-gift-exception",
  "Ausschluss der Ergänzungsregeln für Pflicht- und Anstandsschenkungen nach § 2330 BGB",Examples.cases⟩

end GermanLegalLean.BGB.CompulsoryShareGiftException
