import GermanLegalLean.Statutes.BGB.CompulsoryShareAssessment

namespace GermanLegalLean.BGB.CompulsoryShareCredit

open Std.Internal (Rat mkRat)
open CompulsoryShareBasics (ClaimKey EstateKey EligibleClaimant QuotaBasis estateKey fact gap emit positiveDifference)
open CompulsoryShareAssessment (EstateInventory)
open PerformanceBreach (Occurrence)

abbrev creditSource := "bgb.2315.1.1.specified-inter-vivos-transfer-is-credited-against-compulsory-share"
abbrev additionSource := "bgb.2315.2.1.value-of-the-credited-transfer-is-added-to-the-estate"
abbrev valuationSource := "bgb.2315.2.2.transfer-value-is-determined-at-the-time-of-transfer"
abbrev replacementSource := "bgb.2315.3.1.section-2051-one-applies-correspondingly-to-replacing-descendant"

inductive Direction where
  | compulsoryShare (meantToBeCreditedAgainstThisCompulsoryShare : Evidence)
  | estateEqualizationOnly | none | unknown | disputed
  deriving Repr

structure Transfer where
  estate : EstateKey
  gift : String
  contract : String
  donor : String
  firstRecipient : String
  benefit : String
  conferred : Occurrence
  directionEvent : Occurrence
  effectByInterVivosTransaction : Evidence := .unknown
  direction : Direction := .unknown
  directionLegallyAttachedWhenTransferred : Evidence := .unknown
  deriving Repr

def Transfer.complete (z : Transfer) (a : EligibleClaimant) : Guard := .all [
  a.eligible,
  .check "Zuwendung, Rechtsgeschäft, Erblasser und begünstigte Person sind demselben Erbfall zugeordnet"
    (z.estate == estateKey a.estate && z.donor == a.estate.decedent && !z.firstRecipient.isEmpty &&
      z.firstRecipient != z.donor && !z.contract.isEmpty && !z.gift.isEmpty && !z.benefit.isEmpty &&
      !z.conferred.name.isEmpty && !z.directionEvent.name.isEmpty),
  z.conferred.observed a.estate.asOf "Konkrete Zuwendung ist tatsächlich bewirkt" [creditSource],
  z.directionEvent.observed a.estate.asOf "Die Bestimmung des Erblassers ist für diese konkrete Zuwendung belegt" [creditSource],
  if z.conferred.name == z.directionEvent.name && z.conferred.atTime != z.directionEvent.atTime &&
      z.conferred.established == .yes && z.directionEvent.established == .yes then
    fact creditSource "Zuwendung und ihre rechtliche Anrechnungsbestimmung tragen widersprüchlich dieselbe Kennung zu verschiedenen Zeiten" .disputed
  else if z.conferred.atTime == a.estate.fallAt then
    gap creditSource "Reihenfolge von Zuwendung unter Lebenden und Erbfall bei gleicher Zeitmarke ist festgestellt"
  else .all [
    .check "Die konkrete rechtsgeschäftliche Zuwendung erfolgte noch vor dem Erbfall" (z.conferred.atTime < a.estate.fallAt),
    .check "Die Bestimmung war bei der Zuwendung bereits rechtlich zugeordnet" (z.directionEvent.atTime ≤ z.conferred.atTime)],
  fact creditSource "Der Erblasser hat den genau bezeichneten Vorteil durch Rechtsgeschäft unter Lebenden zugewendet"
    z.effectByInterVivosTransaction,
  fact creditSource "Die konkrete Anrechnungsbestimmung war rechtlich mit der bewirkten Zuwendung verbunden"
    z.directionLegallyAttachedWhenTransferred,
  match z.direction with
  | .compulsoryShare proof => fact creditSource "Die vor oder bei Zuwendung getroffene Bestimmung betrifft die Anrechnung auf genau den Pflichtteil" proof
  | .estateEqualizationOnly | .none => .bottom
  | .unknown => gap creditSource "Ob diese Zuwendung auf den Pflichtteil angerechnet werden soll, ist geklärt"
  | .disputed => fact creditSource "Die Anordnung der Anrechnung der Zuwendung ist streitig" .disputed]

inductive Vacancy where
  | predeceased | disclaimer | anotherLegallyRelevantCause | unknown | disputed
  deriving Repr

structure Substitution where
  claim : ClaimKey
  gift : String
  originalDescendant : String
  successor : String
  vacancy : Occurrence
  cause : Vacancy
  appliedFamily : IntestateSuccession.Facts
  relevantVacancyOfOriginalEstablished : Evidence := .unknown
  originalWouldBearThisExactCredit : Evidence := .unknown
  legallyTakesThisPositionForCompulsoryShare : Evidence := .unknown
  deriving Repr

def Substitution.provenStem (s : Substitution) (a : EligibleClaimant) : Guard :=
  let f := s.appliedFamily
  .all [.check "Die verfügbare gesetzliche Berechnungsakte passt zu demselben Erbfall"
      (estateKey f.context == estateKey a.estate),
    match {f with context.intestacyApplies := .yes}.shares with
    | none => gap replacementSource "Der über die ausgefallene Person laufende rechtliche Nachrückerpfad ist für die Berechnung zugeordnet"
    | some slots =>
      let selected := slots.filter (·.person == s.successor)
      let replacement := selected.any (·.stem.contains s.originalDescendant)
      let diagnosed := match a.relation with
        | .descendant degree .yes => if replacement && !(selected.any (·.stem.length == degree)) then
            fact replacementSource "Die eingesetzte Abstammungslinie widerspricht der konkret festgestellten Familienrolle des beanspruchenden Nachrückers" .disputed
          else .top
        | _ => .top
      .all [diagnosed,.check "Der bezeichnete Nachrücker besitzt im hypothetischen Familienplan einen konkreten Anteil über die ursprüngliche Person"
        replacement]]

def Substitution.applies (s : Substitution) (z : Transfer) (a : EligibleClaimant) : Guard := .all [
  .check "Ausfall, Nachrücken und ursprüngliche Anrechnungszuwendung sind eindeutig derselben Personengruppe und demselben Erbfall zugeordnet"
    (s.claim == a.key && s.gift == z.gift && s.originalDescendant == z.firstRecipient &&
      s.successor == a.beneficiary.id && s.successor != s.originalDescendant && !s.vacancy.name.isEmpty),
  (match a.relation with
   | .descendant _ proof => fact replacementSource "Der bezeichnete Nachrücker ist selbst rechtlicher Abkömmling des Erblassers" proof
   | .unknown => gap replacementSource "Rechtliche Stellung als Abkömmling ist geprüft"
   | .disputed => fact replacementSource "Stellung des Nachrückers als Abkömmling ist streitig" .disputed
   | _ => .bottom),
  s.vacancy.observed a.estate.asOf "Wegfall der ursprünglich vorrangigen Person ist tatsächlich festgestellt" [replacementSource],
  (if (s.vacancy.name == z.conferred.name || s.vacancy.name == z.directionEvent.name) &&
       s.vacancy.established == .yes then
     fact replacementSource "Der Wegfall der ursprünglich vorrangigen Person verwendet die Kennung eines gesonderten Zuwendungsakts" .disputed
   else match s.cause with
   | .predeceased => if s.vacancy.atTime < z.conferred.atTime && s.vacancy.established == .yes &&
        z.conferred.established == .yes && z.effectByInterVivosTransaction == .yes then
       fact replacementSource "Die belegte Zuwendung unter Lebenden an den ursprünglichen Empfänger liegt nach dessen belegtem Tod" .disputed
     else if s.vacancy.atTime == z.conferred.atTime then
       gap replacementSource "Reihenfolge von Zuwendung unter Lebenden und Tod des Empfängers bei gleicher Zeitmarke ist geklärt"
     else if s.vacancy.atTime == a.estate.fallAt then
       gap replacementSource "Reihenfolge des Todes der ursprünglich beschenkten Person und des Erbfalls bei gleicher Zeitmarke ist geklärt"
     else .check "Der ursprünglich Bedachte ist tatsächlich vor dem Erblasser gestorben" (s.vacancy.atTime < a.estate.fallAt)
   | .disclaimer => .check "Wirksame Ausschlagung erfolgte nach dem Erbfall" (a.estate.fallAt ≤ s.vacancy.atTime)
   | .anotherLegallyRelevantCause => .top
   | .unknown => gap replacementSource "Rechtlich einschlägiger Ausfallgrund ist bestimmt"
   | .disputed => fact replacementSource "Rechtlich erheblicher Wegfall oder seine Wirkung ist streitig" .disputed),
  fact replacementSource "Durch dieses Ereignis fiel genau der ursprünglich durch die Zuwendung betroffene Abkömmling für diese Rechtsstellung weg"
    s.relevantVacancyOfOriginalEstablished,
  fact replacementSource "Beim ursprünglich bezeichneten Abkömmling wäre genau diese Zuwendung anzurechnen gewesen"
    s.originalWouldBearThisExactCredit,
  s.provenStem a,
  fact replacementSource "Der Pflichtteilsberechtigte tritt für den betroffenen Pflichtteil rechtlich gerade an die Stelle dieses Abkömmlings"
    s.legallyTakesThisPositionForCompulsoryShare]

structure HistoricalValue where
  estate : EstateKey
  gift : String
  benefit : String
  conferred : String
  valuedAt : Tick
  amount : Nat
  currency : String
  legallyAssessedValueAtTransfer : Evidence := .unknown
  deriving Repr

def HistoricalValue.bound (h : HistoricalValue) (z : Transfer) : Guard := .all [
  .check "Zuwendungsbetrag gehört zu genau dieser Zuwendung, ihrem Gegenstand und dem Stichtag ihrer Bewirkung"
    (h.estate == z.estate && h.gift == z.gift && h.benefit == z.benefit && h.conferred == z.conferred.name &&
      h.valuedAt == z.conferred.atTime && !h.currency.isEmpty),
  fact valuationSource "Der maßgebliche Wert ist für genau diese Zuwendung im Zeitpunkt ihrer Bewirkung rechtlich ermittelt"
    h.legallyAssessedValueAtTransfer]

structure Review where
  claimant : EligibleClaimant
  transfer : Transfer
  appraisal : HistoricalValue
  replacement : Option Substitution := none
  derivesSingleCreditInThisBasis : Evidence := .unknown
  deriving Repr

def Review.creditable (r : Review) : Guard :=
  .all [r.transfer.complete r.claimant,
    r.replacement.elim (.check "Die begünstigte Person der Zuwendung ist der konkret bezeichnete Anspruchsteller"
      (r.transfer.firstRecipient == r.claimant.beneficiary.id)) (·.applies r.transfer r.claimant)]

def Review.substitutionRule (r : Review) : Guard :=
  r.replacement.elim (gap replacementSource "Ein für diese Anrechnung konkret nachfolgender Abkömmling ist bezeichnet")
    (fun found => .all [r.transfer.complete r.claimant,found.applies r.transfer r.claimant])

def Review.valuation (r : Review) : Guard :=
  .all [r.creditable,r.appraisal.bound r.transfer]

def Review.increment (r : Review) (inventory : EstateInventory) : Guard := .all [
  r.valuation,inventory.complete,
  .check "Genau der Nachlass dieser Person und dieselbe Währung sind Grundlage der Berechnung"
    (inventory.claimant.key == r.claimant.key && inventory.currency == r.appraisal.currency),
  fact additionSource "Genau diese berücksichtigte frühere Zuwendung ist in der angegebenen Nachlassbemessung nicht bereits als Hinzurechnung enthalten"
    r.derivesSingleCreditInThisBasis]

structure Amounts where
  originalEstateValue : Int
  increasedEstateValue : Int
  grossCompulsoryShare : Rat
  offsetUpToGrossAmount : Rat
  remainingCompulsoryShare : Rat
  deriving Repr

def Review.amounts (r : Review) (inventory : EstateInventory) (q : QuotaBasis) : Option Amounts := do
  if !(r.increment inventory).established || !(q.supported r.claimant).established then none else
    let starting ← inventory.netAtDeath
    let quota ← q.statutoryQuota r.claimant
    let attributed := Int.ofNat r.appraisal.amount
    let added := starting + attributed
    let gross := mkRat (Int.ofNat added.toNat) 2 * quota
    let amount := mkRat attributed 1
    let remains := positiveDifference gross amount
    pure ⟨starting,added,gross,gross - remains,remains⟩

def Review.findings (r : Review) (inventory : EstateInventory) (q : QuotaBasis) : List (Branch String) :=
  let subject := r.claimant.subject ++ " · " ++ r.transfer.benefit ++ " · " ++ r.transfer.gift
  let t := some r.transfer.conferred.atTime
  let figures := r.amounts inventory q
  [emit "2315-the-specified-inter-vivos-benefit-is-credited-to-this-compulsory-share" subject
     (figures.elim "Die konkret bezeichnete Zuwendung ist auf den Pflichtteil des Anspruchstellers anzurechnen."
       (fun amount => s!"Von der Pflichtteilssumme werden {amount.offsetUpToGrossAmount} angerechnet. Verbleibender Pflichtteil: {amount.remainingCompulsoryShare} kleinere Währungseinheiten ({r.appraisal.currency})."))
     creditSource r.creditable t,
   emit "2315-the-transfer-value-is-added-before-computing-the-compulsory-share" subject
     (figures.elim "Die Zuwendung erhöht die Bemessungsgrundlage, bevor der Pflichtteil berechnet wird."
       (fun amount => s!"Die Bemessung erhöht sich rechnerisch von {amount.originalEstateValue} auf {amount.increasedEstateValue} kleinere Währungseinheiten ({r.appraisal.currency})."))
     additionSource (r.increment inventory) (some r.claimant.estate.fallAt),
   emit "2315-the-historical-value-at-the-transfer-is-the-relevant-amount" subject
     s!"Bei der konkret zugeordneten früheren Zuwendung beträgt der zugrunde gelegte Wert {r.appraisal.amount} kleinere Währungseinheiten ({r.appraisal.currency}) zum Zuwendungszeitpunkt."
     valuationSource r.valuation t,
   emit "2315-the-replacing-descendant-bears-the-credit-following-2051-one-correspondingly" subject
     "Der konkret bezeichnete Nachrücker muss sich als an die Stelle des ausgefallenen Abkömmlings tretende Person die zugeordnete Zuwendung anrechnen lassen."
     replacementSource r.substitutionRule (r.replacement.map (·.vacancy.atTime))]

namespace Examples

open CompulsoryShareBasics.Examples (anna probate q living)
open CompulsoryShareAssessment (ValuedPosition)

private def transfer : Transfer := ⟨estateKey probate,"Lebzeitige Zuwendung Z3","Übertragungsvertrag K3",probate.decedent,
  anna.beneficiary.id,"Konkret bezeichnete Einlage",⟨"Übertragung Ü4",115,.yes⟩,⟨"Bestimmung N5",110,.yes⟩,.yes,
  .compulsoryShare .yes,.yes⟩
private def appraisal : HistoricalValue := ⟨estateKey probate,transfer.gift,transfer.benefit,transfer.conferred.name,
  115,2000000,"EUR",.yes⟩
private def review : Review := ⟨anna,transfer,appraisal,none,.yes⟩
private def bank : ValuedPosition := ⟨anna.key.estate,"Nachlasskonto N3",160,"EUR",10000000,.yes,.appraised .yes⟩
private def inventory : EstateInventory := ⟨anna,"EUR",[⟨bank,.otherwiseEstablished .no⟩],[],.yes⟩
private def netDebt : ValuedPosition := ⟨anna.key.estate,"Nachlassschuld S3",160,"EUR",11000000,.yes,.appraised .yes⟩
private def oversubscribed : EstateInventory := {inventory with liabilities := [netDebt]}
private def grandchild : EligibleClaimant := {anna with relation := .descendant 2 .yes}
private def former := "Als Kind vorverstorbener ursprünglicher Empfänger"
private def family : IntestateSuccession.Family := {
  people := [⟨former,{atFall := .predeceased}⟩,anna.beneficiary,living "Anderer Stamm A5"]
  legalRelationshipsReviewed := .yes
  descendants := ⟨[.line former .yes .yes [.line anna.beneficiary.id .yes .yes []],
    .line "Anderer Stamm A5" .yes .yes []],.yes⟩
  parents := {noEligibleSecondOrder := .yes} }
private def hypothetical : IntestateSuccession.Facts := ⟨probate,family,none,.yes,[],[]⟩
private def predecessor : Substitution := ⟨grandchild.key,transfer.gift,former,anna.beneficiary.id,
  ⟨"Vorversterben der ursprünglich bedachten Person V6",150,.yes⟩,.predeceased,hypothetical,.yes,.yes,.yes⟩
private def substituted : Review := {
  review with
  claimant := grandchild
  transfer.firstRecipient := former
  replacement := some predecessor }
private def outsideStem : Substitution := {
  predecessor with
  appliedFamily.family.descendants.roots := [.line former .yes .yes [],.line anna.beneficiary.id .yes .yes [],
    .line "Anderer Stamm A5" .yes .yes []] }
private def additionalStem : Substitution := {
  predecessor with
  appliedFamily.family.descendants.roots := .line anna.beneficiary.id .yes .yes [] ::
    predecessor.appliedFamily.family.descendants.roots }
private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

set_option maxRecDepth 20000
set_option maxHeartbeats 49000000

theorem the_exact_historical_transfer_increases_the_base_and_is_then_credited_once :
    review.creditable.established && (review.increment inventory).established &&
    (review.amounts inventory q).map Amounts.increasedEstateValue = some 12000000 &&
    (review.amounts inventory q).map Amounts.grossCompulsoryShare = some 3000000 &&
    (review.amounts inventory q).map Amounts.offsetUpToGrossAmount = some 2000000 &&
    (review.amounts inventory q).map Amounts.remainingCompulsoryShare = some 1000000 &&
    (review.amounts oversubscribed q).map Amounts.grossCompulsoryShare = some 250000 &&
    (review.amounts oversubscribed q).map Amounts.remainingCompulsoryShare = some 0 &&
    ({review with derivesSingleCreditInThisBasis := .no}.amounts inventory q).isNone &&
    ({review with appraisal.valuedAt := 160}.amounts inventory q).isNone &&
    ({review with transfer.direction := .estateEqualizationOnly}.creditable).established false &&
    ({review with transfer.directionEvent.atTime := 116}.creditable).established false &&
    openGuard ({review with transfer.direction := .unknown}.creditable) := by decide

theorem a_true_replacement_in_the_documented_legal_line_inherits_the_exact_credit :
    substituted.substitutionRule.established && substituted.creditable.established &&
    (substituted.amounts {inventory with claimant := grandchild} (.fromIntestate hypothetical .yes .yes)).map
      Amounts.remainingCompulsoryShare = some 1000000 &&
    ({substituted with replacement := some outsideStem}.creditable).established false &&
    disputed ({substituted with claimant := anna}.creditable) &&
    ({substituted with claimant := anna,replacement := some additionalStem}.creditable).established &&
    disputed ({substituted with replacement := some {predecessor with vacancy.atTime := 112}}.creditable) &&
    ({substituted with replacement := some {predecessor with originalWouldBearThisExactCredit := .no}}.creditable).established false := by decide

private def row (id description : String) (results : List (Branch String)) : PackageCase :=
  ⟨"CPCR-" ++ id,description,results,some probate.asOf,[],
    ["Der Wert der früheren Zuwendung und der Nettowert des Nachlasses beruhen auf verschiedenen gesetzlichen Bezugszeitpunkten."]⟩

def cases : List PackageCase := [
  row "CREDIT-FROM-EXPRESS-DIRECTION" "Eine genau bezeichnete lebzeitige Zuwendung wird mit der rechtlich verknüpften Anrechnungsbestimmung und ihrem historischen Wert in die Berechnung aufgenommen."
    (review.findings inventory q),
  row "VALUE-AT-WRONG-DATE" "Der belegte Zuwendungswert wird zu Unrecht erst für den Zeitpunkt des Erbfalls angegeben."
    ({review with appraisal.valuedAt := 160}.findings inventory q),
  row "OTHER-KIND-OF-DIRECTION" "Die Anordnung betrifft ausdrücklich nur einen Ausgleich bei der Erbauseinandersetzung."
    ({review with transfer.direction := .estateEqualizationOnly}.findings inventory q),
  row "DIRECTION-ONLY-AFTER-TRANSFER" "Die Anrechnungsbestimmung ist erst nach der vollzogenen Zuwendung abgegeben worden."
    ({review with transfer.directionEvent.atTime := 116}.findings inventory q),
  row "ALREADY-INCLUDED-IN-ESTATE-BASIS" "Die übergebene Bemessungsgrundlage enthält genau diese Zuwendung bereits als Hinzurechnung."
    ({review with derivesSingleCreditInThisBasis := .no}.findings inventory q),
  row "NEGATIVE-NET-BEFORE-ATTRIBUTION" "Der zunächst negative Nettoansatz erhöht sich durch die historische Zuwendung. Die Anrechnung erreicht den ganzen aus dem erhöhten Ansatz berechneten Pflichtteil."
    (review.findings oversubscribed q),
  row "CREDIT-TRANSFERS-TO-THE-DESCENDANT" "Die Tochter des vorverstorbenen ursprünglich Bedachten tritt in seinen genau geprüften gesetzlichen Stamm ein und trägt dessen Anrechnung."
    (substituted.findings {inventory with claimant := grandchild} (.fromIntestate hypothetical .yes .yes)),
  row "DIFFERENT-DESCENDANT-LINE" "Die nach dem Erbfall berücksichtigte Person kommt über eine andere gesetzliche Linie zum Zuge und ersetzt die zunächst bedachte Person nicht."
    ({substituted with replacement := some outsideStem}.findings {inventory with claimant := grandchild} q)]

end Examples

def package : Package := ⟨"compulsory-share-credit",
  "Anrechnung konkret bestimmter früherer Zuwendungen nach § 2315 BGB",Examples.cases⟩

end GermanLegalLean.BGB.CompulsoryShareCredit
