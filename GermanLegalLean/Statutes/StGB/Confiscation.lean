import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.StGB.Confiscation

open BGB (Branch Package PackageCase)

abbrev proceedsSource := "stgb.73.1.1.confiscation-of-proceeds"
abbrev benefitsSource := "stgb.73.2.1.confiscation-of-benefits"
abbrev surrogateSource := "stgb.73.3.1.surrogate-confiscation"
abbrev extendedSource := "stgb.73a.1.1.extended-confiscation"
abbrev priorSource := "stgb.73a.2.1.prior-order-considered"
abbrev thirdSource := "stgb.73b.1.1.against-non-participant"
abbrev actedForSource := "stgb.73b.1.1.1.acted-for-third-party"
abbrev gratuitousSource := "stgb.73b.1.1.2.gratuitous-transfer"
abbrev badFaithSource := "stgb.73b.1.1.2.transfer-with-knowledge"
abbrev heirSource := "stgb.73b.1.1.3.heir"
abbrev legateeSource := "stgb.73b.1.1.3.compulsory-heir-or-legatee"
abbrev goodFaithSource := "stgb.73b.1.2.prior-good-faith-purchaser"
abbrev thirdBenefitsSource := "stgb.73b.2.1.value-equivalent-and-benefits"
abbrev thirdSurrogateSource := "stgb.73b.3.1.surrogates"
abbrev valueSource := "stgb.73c.1.value-instead-of-object"
abbrev shortfallSource := "stgb.73c.2.value-shortfall"

/-- Eingaben zu §§ 73 bis 73c StGB. „Durch die Tat oder für sie erlangt“, Herkunft, Kenntnis oder Kennenmüssen und die Unmöglichkeit der Einziehung sind festgestellte Wertungen; Beträge sind volle Euro. -/
structure Claim where
  holder : String
  /-- Eine rechtswidrige Tat ist begangen worden. -/
  wrongfulAct : Evidence := .yes
  /-- Der Betroffene ist Täter oder Teilnehmer. -/
  offender : Evidence := .yes
  /-- Durch die Tat oder für sie wurde etwas erlangt. -/
  obtained : Evidence := .yes
  /-- Wert des Erlangten in Euro. -/
  obtainedValue : Nat := 0
  /-- Wert des noch einziehbaren Gegenstands in Euro. -/
  remainingValue : Nat := 0
  /-- Die Einziehung des Gegenstandes ist nicht möglich (Beschaffenheit oder anderer Grund). -/
  impossible : Evidence := .no
  /-- Nutzungen aus dem Erlangten wurden gezogen. -/
  benefits : Evidence := .no
  /-- § 73 Abs. 3 Nr. 1: durch Veräußerung oder als Ersatz für Zerstörung, Beschädigung oder Entziehung erworben. -/
  sold : Evidence := .no
  /-- § 73 Abs. 3 Nr. 2: auf Grund eines erlangten Rechts erworben. -/
  byRight : Evidence := .no
  /-- Das Gericht übt sein Ermessen für die Einziehung des Ersatzgegenstandes aus („kann“). -/
  discretion : Evidence := .no
  /-- Das Gericht sieht von der Einziehung des Ersatzgegenstandes ab. -/
  waived : Evidence := .no
  /-- § 73a Abs. 1: Gegenstand des Täters oder Teilnehmers. -/
  ownObject : Evidence := .no
  /-- § 73a Abs. 1: durch andere rechtswidrige Taten oder für sie erlangt. -/
  fromOtherActs : Evidence := .no
  /-- § 73a Abs. 2: Beteiligung an einer anderen Tat vor der Anordnung; erneute Entscheidung über die Einziehung. -/
  furtherDecision : Evidence := .no
  /-- § 73a Abs. 2: Eine frühere Anordnung ist ergangen. -/
  priorOrder : Evidence := .no
  /-- § 73b Abs. 1 Nr. 1: Der Täter hat für den anderen gehandelt. -/
  actedFor : Evidence := .no
  /-- § 73b Abs. 1 Nr. 2 Buchst. a: unentgeltlich oder ohne rechtlichen Grund übertragen. -/
  gratuitous : Evidence := .no
  /-- § 73b Abs. 1 Nr. 2 Buchst. b: übertragen. -/
  transferred : Evidence := .no
  /-- § 73b Abs. 1 Nr. 2 Buchst. b: Der Empfänger erkannte oder hätte erkennen müssen, dass das Erlangte aus einer rechtswidrigen Tat herrührt. -/
  knewOrShould : Evidence := .no
  /-- § 73b Abs. 1 Nr. 3 Buchst. a. -/
  heir : Evidence := .no
  /-- § 73b Abs. 1 Nr. 3 Buchst. b: Pflichtteilsberechtigter oder Vermächtnisnehmer. -/
  legatee : Evidence := .no
  /-- § 73b Abs. 1 Satz 2: Zuvor erhielt ein gutgläubiger Dritter das Erlangte entgeltlich und mit rechtlichem Grund. -/
  priorGoodFaithPurchaser : Evidence := .no
  /-- § 73b Abs. 2: ein Gegenstand, der dem Wert des Erlangten entspricht. -/
  equivalent : Evidence := .no
  deriving Repr

namespace Claim

/-- § 73 Abs. 1 Satz 1. -/
def perpetrator (c : Claim) : Guard := .all [
  .fact "Eine rechtswidrige Tat ist begangen worden" c.wrongfulAct [proceedsSource],
  .fact "Der Betroffene ist Täter oder Teilnehmer" c.offender [proceedsSource],
  .fact "Durch die Tat oder für sie wurde etwas erlangt" c.obtained [proceedsSource]]

def possible (c : Claim) : Guard :=
  .deny (.fact "Die Einziehung des Gegenstandes ist nicht möglich" c.impossible [valueSource])

/-- Einziehung des Gegenstandes: § 73 Abs. 1, solange sie möglich ist (sonst § 73c). -/
def objectOrder (c : Claim) : Guard := .all [c.perpetrator, c.possible]

def surrogateAcquired (c : Claim) (src : String) : Guard := .all [
  .any [.fact "Erwerb durch Veräußerung des Erlangten oder als Ersatz für Zerstörung, Beschädigung oder Entziehung" c.sold [src],
        .fact "Erwerb auf Grund eines erlangten Rechts" c.byRight [src]],
  .fact "Das Gericht übt sein Ermessen für den Ersatzgegenstand aus" c.discretion [src]]

/-- § 73 Abs. 2: Nutzungen werden „auch“ eingezogen. -/
def benefitsOrder (c : Claim) : Guard := .all [c.perpetrator,
  .fact "Nutzungen aus dem Erlangten wurden gezogen" c.benefits [benefitsSource]]

/-- § 73 Abs. 3: Kann-Vorschrift; ohne Ermessensausübung keine Einziehung des Ersatzgegenstandes. -/
def surrogateOrder (c : Claim) : Guard := .all [c.perpetrator, c.surrogateAcquired surrogateSource]

/-- § 73a Abs. 1. -/
def extendedOrder (c : Claim) : Guard := .all [
  .fact "Eine rechtswidrige Tat ist begangen worden" c.wrongfulAct [extendedSource],
  .fact "Der Gegenstand gehört dem Täter oder Teilnehmer" c.ownObject [extendedSource],
  .fact "Der Gegenstand ist durch andere rechtswidrige Taten oder für sie erlangt" c.fromOtherActs [extendedSource]]

/-- § 73a Abs. 2. -/
def priorOrderConsidered (c : Claim) : Guard := .all [c.extendedOrder,
  .fact "Beteiligung an anderer Tat vor der Anordnung, erneut ist über die Einziehung zu entscheiden" c.furtherDecision [priorSource],
  .fact "Eine frühere Anordnung ist ergangen" c.priorOrder [priorSource]]

def nonOffender (c : Claim) : Guard := .all [
  .fact "Eine rechtswidrige Tat ist begangen worden" c.wrongfulAct [thirdSource],
  .deny (.fact "Der Betroffene ist Täter oder Teilnehmer" c.offender [thirdSource]),
  .fact "Durch die Tat wurde etwas erlangt" c.obtained [thirdSource]]

def actedForThird (c : Claim) : Guard :=
  .fact "Der Täter oder Teilnehmer hat für den anderen gehandelt" c.actedFor [actedForSource]

def gratuitousTransfer (c : Claim) : Guard :=
  .fact "Das Erlangte wurde unentgeltlich oder ohne rechtlichen Grund übertragen" c.gratuitous [gratuitousSource]

def knowingTransfer (c : Claim) : Guard := .all [
  .fact "Das Erlangte wurde übertragen" c.transferred [badFaithSource],
  .fact "Der Empfänger erkannte oder hätte erkennen müssen, dass es aus einer rechtswidrigen Tat herrührt" c.knewOrShould [badFaithSource]]

def inherited (c : Claim) : Guard :=
  .fact "Das Erlangte ist als Erbe übergegangen" c.heir [heirSource]

def bequeathed (c : Claim) : Guard :=
  .fact "Das Erlangte wurde als Pflichtteilsberechtigtem oder Vermächtnisnehmer übertragen" c.legatee [legateeSource]

/-- Satz 2: Nr. 2 und 3 gelten nicht, wenn zuvor ein gutgläubiger Dritter entgeltlich und mit rechtlichem Grund erwarb. -/
def noGoodFaithPurchaser (c : Claim) : Guard :=
  .deny (.fact "Ein gutgläubiger Dritter erwarb das Erlangte zuvor entgeltlich und mit rechtlichem Grund" c.priorGoodFaithPurchaser [goodFaithSource])

/-- Nr. 2 oder Nr. 3 mit Satz 2. -/
def transferee (c : Claim) : Guard := .all [
  .any [c.gratuitousTransfer, c.knowingTransfer, c.inherited, c.bequeathed], c.noGoodFaithPurchaser]

/-- § 73b Abs. 1. -/
def thirdParty (c : Claim) : Guard := .all [c.nonOffender, .any [c.actedForThird, c.transferee]]

/-- § 73b Abs. 2. -/
def thirdBenefits (c : Claim) : Guard := .all [c.nonOffender, c.transferee,
  .any [.fact "Ein Gegenstand, der dem Wert des Erlangten entspricht" c.equivalent [thirdBenefitsSource],
        .fact "Nutzungen wurden gezogen" c.benefits [thirdBenefitsSource]]]

/-- § 73b Abs. 3. -/
def thirdSurrogate (c : Claim) : Guard := .all [c.nonOffender, c.transferee, c.surrogateAcquired thirdSurrogateSource]

def basis (c : Claim) : Guard := .any [c.perpetrator, c.thirdParty]

/-- § 73c Satz 1. -/
def valueOrder (c : Claim) : Guard := .all [c.basis,
  .any [.fact "Die Einziehung des Gegenstandes ist nicht möglich" c.impossible [valueSource],
        .fact "Das Gericht sieht von der Einziehung des Ersatzgegenstandes ab" c.waived [valueSource]]]

/-- § 73c Satz 2: neben der Einziehung eines Gegenstandes, soweit dessen Wert hinter dem Erlangten zurückbleibt. -/
def shortfallOrder (c : Claim) : Guard := .all [c.basis, c.possible,
  .check "Der Wert des Gegenstandes bleibt hinter dem Wert des zunächst Erlangten zurück" (decide (c.remainingValue < c.obtainedValue))]

/-- Betrag der Wertersatzeinziehung nach § 73c: Wert des Erlangten, bei Satz 2 nur der Fehlbetrag. -/
def valueAmount (c : Claim) : Nat :=
  if c.impossible == .yes || c.waived == .yes then c.obtainedValue else c.obtainedValue - c.remainingValue

def findings (c : Claim) : List (Branch String) :=
  let f (id : String) (src : List String) (out : String) (g : Guard) : Branch String := ⟨id, src, c.holder, out, g, none⟩
  [f "stgb-73-1-object" [proceedsSource, valueSource] "Das Gericht ordnet die Einziehung des Erlangten an" c.objectOrder,
   f "stgb-73-2-benefits" [benefitsSource] "Das Gericht ordnet auch die Einziehung der Nutzungen an" c.benefitsOrder,
   f "stgb-73-3-surrogate" [surrogateSource] "Das Gericht kann die Einziehung des Ersatzgegenstandes anordnen" c.surrogateOrder,
   f "stgb-73a-1-extended" [extendedSource] "Das Gericht ordnet die erweiterte Einziehung an" c.extendedOrder,
   f "stgb-73a-2-prior" [priorSource] "Das Gericht berücksichtigt die frühere Anordnung" c.priorOrderConsidered,
   f "stgb-73b-1-third" [thirdSource, actedForSource, gratuitousSource, badFaithSource, heirSource, legateeSource, goodFaithSource]
     "Die Einziehung richtet sich gegen den anderen, der nicht Täter oder Teilnehmer ist" c.thirdParty,
   f "stgb-73b-nr1" [actedForSource] "Der andere hat durch die Tat etwas erlangt, der Täter handelte für ihn" (.all [c.nonOffender, c.actedForThird]),
   f "stgb-73b-nr2a" [gratuitousSource] "Das Erlangte wurde dem anderen unentgeltlich übertragen" (.all [c.nonOffender, c.gratuitousTransfer]),
   f "stgb-73b-nr2b" [badFaithSource] "Das Erlangte wurde dem anderen in Kenntnis oder fahrlässiger Unkenntnis der Herkunft übertragen" (.all [c.nonOffender, c.knowingTransfer]),
   f "stgb-73b-nr3a" [heirSource] "Das Erlangte ging auf den anderen als Erben über" (.all [c.nonOffender, c.inherited]),
   f "stgb-73b-nr3b" [legateeSource] "Das Erlangte wurde dem anderen als Pflichtteilsberechtigten oder Vermächtnisnehmer übertragen" (.all [c.nonOffender, c.bequeathed]),
   f "stgb-73b-satz2" [goodFaithSource] "Die Ausnahme zugunsten des gutgläubigen Vorerwerbers steht nicht entgegen" c.noGoodFaithPurchaser,
   f "stgb-73b-2-third-benefits" [thirdBenefitsSource] "Das Gericht ordnet gegen den anderen auch die Einziehung des Wertgegenstandes oder der Nutzungen an" c.thirdBenefits,
   f "stgb-73b-3-third-surrogate" [thirdSurrogateSource] "Das Gericht kann gegen den anderen die Einziehung des Erworbenen anordnen" c.thirdSurrogate,
   f "stgb-73c-1-value" [valueSource] "Das Gericht ordnet die Einziehung eines Geldbetrages in Höhe des Wertes des Erlangten an" c.valueOrder,
   f "stgb-73c-2-shortfall" [shortfallSource] "Das Gericht ordnet neben dem Gegenstand die Einziehung des Fehlbetrages an" c.shortfallOrder]

end Claim

namespace Examples

/-- Täter, der 50 000 Euro erlangt hat; der Gegenstand ist noch vorhanden. -/
def thief : Claim := { holder := "Anton Weiß", obtainedValue := 50000, remainingValue := 50000 }

/-- Ein Dritter, der nicht Täter ist. -/
def third : Claim := { thief with holder := "Berta Roth", offender := .no, remainingValue := 0 }

theorem object_needs_act_and_gain :
    thief.objectOrder.established ∧
    ({ thief with wrongfulAct := .no } : Claim).objectOrder.established false ∧
    ({ thief with obtained := .unknown } : Claim).objectOrder.established = false ∧
    ({ thief with offender := .no } : Claim).objectOrder.established false := by decide

theorem benefits_and_surrogates_follow_the_proceeds :
    ({ thief with benefits := .yes } : Claim).benefitsOrder.established ∧
    ({ thief with benefits := .yes, obtained := .no } : Claim).benefitsOrder.established false ∧
    ({ thief with sold := .yes, discretion := .yes } : Claim).surrogateOrder.established ∧
    ({ thief with sold := .yes } : Claim).surrogateOrder.established false ∧
    ({ thief with byRight := .yes, discretion := .yes } : Claim).surrogateOrder.established := by decide

theorem extended_needs_offence_and_origin :
    ({ thief with obtained := .no, ownObject := .yes, fromOtherActs := .yes } : Claim).extendedOrder.established ∧
    ({ thief with ownObject := .yes, fromOtherActs := .unknown } : Claim).extendedOrder.established = false ∧
    ({ thief with wrongfulAct := .no, ownObject := .yes, fromOtherActs := .yes } : Claim).extendedOrder.established false ∧
    ({ thief with ownObject := .yes, fromOtherActs := .yes, furtherDecision := .yes, priorOrder := .yes } : Claim).priorOrderConsidered.established ∧
    ({ thief with ownObject := .yes, fromOtherActs := .yes, furtherDecision := .yes } : Claim).priorOrderConsidered.established false := by decide

theorem third_party_needs_a_transfer_ground :
    ({ third with gratuitous := .yes } : Claim).thirdParty.established ∧
    ({ third with transferred := .yes, knewOrShould := .yes } : Claim).thirdParty.established ∧
    ({ third with transferred := .yes, knewOrShould := .no } : Claim).thirdParty.established false ∧
    ({ third with actedFor := .yes } : Claim).thirdParty.established ∧
    ({ third with heir := .yes } : Claim).thirdParty.established ∧
    ({ third with gratuitous := .yes, offender := .yes } : Claim).thirdParty.established false := by decide

theorem prior_good_faith_purchaser_protects_later_acquirers :
    ({ third with gratuitous := .yes, priorGoodFaithPurchaser := .yes } : Claim).thirdParty.established false ∧
    ({ third with heir := .yes, priorGoodFaithPurchaser := .yes } : Claim).thirdParty.established false ∧
    ({ third with actedFor := .yes, priorGoodFaithPurchaser := .yes } : Claim).thirdParty.established ∧
    ({ third with gratuitous := .yes, benefits := .yes } : Claim).thirdBenefits.established ∧
    ({ third with actedFor := .yes, benefits := .yes } : Claim).thirdBenefits.established false := by decide

theorem value_replaces_missing_object :
    ({ thief with impossible := .yes, remainingValue := 0 } : Claim).objectOrder.established false ∧
    ({ thief with impossible := .yes, remainingValue := 0 } : Claim).valueOrder.established ∧
    ({ thief with impossible := .yes, remainingValue := 0 } : Claim).valueAmount = 50000 ∧
    ({ third with gratuitous := .yes, impossible := .yes } : Claim).valueOrder.established ∧
    thief.valueOrder.established = false := by decide

theorem partial_value_is_shortfall :
    ({ thief with remainingValue := 20000 } : Claim).shortfallOrder.established ∧
    ({ thief with remainingValue := 20000 } : Claim).valueAmount = 30000 ∧
    ({ thief with remainingValue := 20000 } : Claim).objectOrder.established ∧
    thief.shortfallOrder.established = false ∧
    ({ thief with remainingValue := 70000 } : Claim).valueAmount = 0 := by decide

private def demo (id description : String) (c : Claim) : PackageCase :=
  ⟨"stgb-" ++ id, description, c.findings, none, [],
    ["Tat, Erlangen, Herkunft, Kenntnis, Unmöglichkeit der Einziehung und Ermessen sind vom Gericht festgestellt; Beträge in Euro."]⟩

def cases : List PackageCase := [
  demo "73-object" "Der Täter erlangte 50 000 Euro durch Betrug; der Gegenstand ist vorhanden." thief,
  demo "73-not-wrongful" "Keine rechtswidrige Tat festgestellt." { thief with wrongfulAct := .no },
  demo "73-benefits" "Der Täter zog Zinsen aus dem Erlangten." { thief with benefits := .yes },
  demo "73-surrogate" "Das Erlangte wurde verkauft; das Gericht übt sein Ermessen für den Erlös aus."
    { thief with sold := .yes, discretion := .yes },
  demo "73-surrogate-no-discretion" "Das Erlangte wurde verkauft; das Gericht macht von der Kann-Vorschrift keinen Gebrauch."
    { thief with sold := .yes },
  demo "73c-gone" "Das Erlangte ist verbraucht; die Einziehung des Gegenstandes ist unmöglich, Wertersatz wird angeordnet."
    { thief with impossible := .yes, remainingValue := 0 },
  demo "73c-partial" "Der Gegenstand ist beschädigt und nur noch 20 000 Euro wert; neben ihm wird der Fehlbetrag eingezogen."
    { thief with remainingValue := 20000 },
  demo "73c-waived" "Das Erlangte wurde veräußert; das Gericht sieht von der Einziehung des Erlöses ab und zieht Wertersatz ein."
    { thief with impossible := .yes, remainingValue := 0, sold := .yes, waived := .yes },
  demo "73a-extended" "Verurteilung wegen einer Tat; die Gegenstände des Täters stammen aus anderen rechtswidrigen Taten."
    { thief with obtained := .no, ownObject := .yes, fromOtherActs := .yes },
  demo "73a-origin-unknown" "Verurteilung wegen einer Tat; die Herkunft der Gegenstände aus anderen Taten ist nicht festgestellt."
    { thief with obtained := .no, ownObject := .yes, fromOtherActs := .unknown },
  demo "73a-prior-order" "Neue Beteiligung vor der Anordnung; über die Einziehung ist erneut zu entscheiden, eine frühere Anordnung liegt vor."
    { thief with obtained := .no, ownObject := .yes, fromOtherActs := .yes, furtherDecision := .yes, priorOrder := .yes },
  demo "73b-gratuitous" "Der Täter schenkte das Erlangte seiner Schwester." { third with gratuitous := .yes },
  demo "73b-bad-faith" "Der Käufer erkannte, dass das Erlangte aus einer Straftat stammt."
    { third with transferred := .yes, knewOrShould := .yes },
  demo "73b-acted-for" "Der Täter handelte für eine GmbH, die das Erlangte erhielt." { third with actedFor := .yes },
  demo "73b-heir-benefits" "Die Erbin erhielt das Erlangte und zog Nutzungen."
    { third with heir := .yes, benefits := .yes },
  demo "73b-legatee-surrogate" "Der Vermächtnisnehmer verkaufte das Erlangte; das Gericht übt sein Ermessen aus."
    { third with legatee := .yes, sold := .yes, discretion := .yes },
  demo "73b-good-faith-buyer" "Der Käufer zahlte den Preis und wusste nichts von der Herkunft."
    { third with transferred := .yes, knewOrShould := .no },
  demo "73b-after-good-faith-purchase" "Unentgeltlicher Erwerb, aber zuvor erwarb ein gutgläubiger Dritter entgeltlich."
    { third with gratuitous := .yes, priorGoodFaithPurchaser := .yes }
]

end Examples

def package : Package := ⟨"confiscation","Einziehung von Taterträgen nach §§ 73, 73a, 73b, 73c StGB",Examples.cases⟩

end GermanLegalLean.StGB.Confiscation
