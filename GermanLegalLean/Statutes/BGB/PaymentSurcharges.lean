import GermanLegalLean.Statutes.BGB.CivilIdentity
import GermanLegalLean.Statutes.BGB.Deadlines

namespace GermanLegalLean.BGB.PaymentSurcharges

open PerformanceBreach (Occurrence)

abbrev coreSource := "bgb.270a.1.sepa-core-direct-debit"
abbrev businessSource := "bgb.270a.1.sepa-business-direct-debit"
abbrev transferSource := "bgb.270a.1.sepa-credit-transfer"
abbrev cardsSource := "bgb.270a.1.card-use-charge"
abbrev consumerSource := "bgb.270a.2.consumer-card-transaction"
abbrev chapterSource := "bgb.270a.2.chapter-ii-coverage"

private def premise (source label : String) (value : Evidence) : Guard := .fact label value [source]
private def finding (id : String) (sources : List String) (subject outcome : String) (condition : Guard) : Branch String :=
  ⟨id, sources, subject, outcome, condition, none⟩

structure FeeKey where
  debt : String
  clause : String
  payment : String
  instrument : String
  debtor : String
  creditor : String
  deriving BEq, Repr

def FeeKey.identified (key : FeeKey) : Guard :=
  .check "Schuldverhältnis, Entgeltabrede, Zahlungsvariante und beide Parteien sind konkret bezeichnet"
    (!key.debt.isEmpty && !key.clause.isEmpty && !key.payment.isEmpty && !key.instrument.isEmpty &&
      !key.debtor.isEmpty && !key.creditor.isEmpty && key.debtor != key.creditor)

inductive PaymentMeans where
  | sepaCoreDirectDebit | sepaBusinessDirectDebit | sepaCreditTransfer | paymentCard | other
  deriving BEq, Repr

inductive ChargedUse where
  | means (instrument : PaymentMeans) | independentlyChargedService (service : String)
  | mainConsideration | unknown | disputed
  deriving Repr

def ChargedUse.matches (c : ChargedUse) (means : PaymentMeans) : Evidence := match c with
  | .means m => if m == means then .yes else .no
  | .independentlyChargedService service => if service.isEmpty then .unknown else .no
  | .mainConsideration => .no
  | .unknown => .unknown | .disputed => .disputed

inductive FeeRelationship where
  | underlyingDebt | paymentServiceAgreement | other | unknown | disputed
  deriving Repr

def FeeRelationship.underlying : FeeRelationship → Evidence
  | .underlyingDebt => .yes | .paymentServiceAgreement | .other => .no
  | .unknown => .unknown | .disputed => .disputed

structure TransitionFacts where
  debt : String
  aroseOn : Deadlines.Date
  dateOfLegalArisingEstablished : Evidence := .unknown
  deriving Repr

def TransitionFacts.applies (t : TransitionFacts) (key : FeeKey) : Guard :=
  if t.debt != key.debt then premise coreSource "Entstehungszeitpunkt gerade dieses Schuldverhältnisses fehlt" .unknown
  else if t.dateOfLegalArisingEstablished == .yes then
    .check (s!"Schuldverhältnis entstand am {Deadlines.dateText t.aroseOn} am oder nach dem 13. Januar 2018 (Art. 229 § 45 Abs. 5 EGBGB)")
      ((compare (Std.Time.PlainDate.ofYearMonthDayClip 2018 1 13) t.aroseOn).isLE)
  else premise coreSource "Das rechtlich maßgebliche Entstehungsdatum ist noch nicht sicher festgestellt"
    (if t.dateOfLegalArisingEstablished == .disputed then .disputed else .unknown)

inductive ConsumerStatus where
  | assessedForPayment (isQualifyingConsumerTransaction : Evidence)
  | fromCivilIdentity (facts : CivilIdentity.TransactionFacts) (personIsRelevantForThisPayment : Evidence)
  deriving Repr

structure ConsumerReview where
  key : FeeKey
  referenceTime : Tick
  status : ConsumerStatus
  deriving Repr

def ConsumerReview.applies (r : ConsumerReview) (key : FeeKey) (referenceTime asOf : Tick) : Guard :=
  let openRole := premise consumerSource "Verbraucherbefund für den rechtlich relevanten konkreten Zahlungsvorgang" .unknown
  if r.key != key || r.referenceTime != referenceTime then openRole
  else match r.status with
  | .assessedForPayment value => premise consumerSource "Dieser Kartenzahlungsvorgang ist rechtlich als Zahlungsvorgang mit Verbrauchern beurteilt" value
  | .fromCivilIdentity facts matched =>
    if !(facts.party == key.debtor || facts.party == key.creditor) || facts.act.name != key.payment ||
        facts.act.atTime != referenceTime || asOf < facts.asOf then openRole
    else
      match (CivilIdentity.statusRules facts).find? (·.id == "consumer-primarily-private-purpose") with
      | none => openRole
      | some consumer =>
        if matched == .yes then
          .all [premise consumerSource "Geprüfte Person ist im Sinne des § 270a Satz 2 für diesen Kartenzahlungsvorgang relevant" .yes,
            consumer.guard]
        else .any [premise consumerSource "Die §-13-Akte betrifft die für diesen Kartenzahlungsvorgang maßgebliche Person" matched, openRole]

/-- The approved legal classification of precisely this card transaction. An
    instrument's brand, underlying funding channel, or consumer label alone
    does not establish the Regulation's scope. -/
structure ChapterIIReview where
  key : FeeKey
  referenceTime : Tick
  regulationVersionIdentifiedAndApplicable : Evidence := .unknown
  chapterIILegallyApplicable : Evidence := .unknown
  deriving Repr

def ChapterIIReview.applies (r : ChapterIIReview) (key : FeeKey) (referenceTime : Tick) : Guard :=
  let openScope := premise chapterSource "Anwendbarkeit von Kapitel II der Verordnung (EU) 2015/751 auf konkret diesen Kartenzahlungsvorgang ist offen" .unknown
  if r.key != key || r.referenceTime != referenceTime then openScope
  else
    let version := premise chapterSource "Die für den Zahlungsvorgang maßgebliche EU-Fassung ist rechtlich zugeordnet"
      r.regulationVersionIdentifiedAndApplicable
    if version.established then
      .all [version, premise chapterSource "Kapitel II ist in Bezug auf genau diesen Zahlungsvorgang anwendbar" r.chapterIILegallyApplicable]
    else .any [version, openScope]

structure SurchargeCase where
  key : FeeKey
  asOf : Tick
  paymentReference : Tick
  agreement : Occurrence
  legalTextApplies : Evidence := .unknown
  transition : Option TransitionFacts := none
  agreementWouldBindThisDebtorToAnIdentifiedCharge : Evidence := .unknown
  relationship : FeeRelationship := .unknown
  chargedUse : ChargedUse := .unknown
  underlyingFunding : Option PaymentMeans := none
  consumer : Option ConsumerReview := none
  chapterII : Option ChapterIIReview := none
  deriving Repr

def SurchargeCase.base (f : SurchargeCase) (source : String) : Guard := .all [f.key.identified,
  premise source "Die gepinnte Vorschrift ist für diesen Fall einschlägig" f.legalTextApplies,
  match f.transition with
  | none => .top
  | some t => t.applies f.key,
  f.agreement.observed f.asOf "Die konkrete Abrede wurde getroffen und zeitlich zugeordnet" [source],
  premise source "Die Klausel legt gerade dem bezeichneten Schuldner ein Entgelt in der beurteilten Zahlungsvariante auf"
    f.agreementWouldBindThisDebtorToAnIdentifiedCharge]

def SurchargeCase.forMeans (f : SurchargeCase) (means : PaymentMeans) (source : String) : Guard :=
  premise source (s!"Gerade die Nutzung des rechtlich bezeichneten Zahlungswegs ist der Grund für das konkrete Entgelt ({repr means})")
    (f.chargedUse.matches means)

def SurchargeCase.consumerPayment (f : SurchargeCase) : Guard := match f.consumer with
  | none => premise consumerSource "Verbraucherstatus des maßgeblichen Kartenzahlungsvorgangs ist noch ungeklärt" .unknown
  | some r => r.applies f.key f.paymentReference f.asOf

def SurchargeCase.chapterApplies (f : SurchargeCase) : Guard := match f.chapterII with
  | none => premise chapterSource "Anwendbarkeit von Kapitel II auf die konkrete Karte in dieser Zahlungsvariante ist noch ungeklärt" .unknown
  | some r => r.applies f.key f.paymentReference

def SurchargeCase.cardReference (f : SurchargeCase) (source : String) : Guard :=
  if f.paymentReference ≤ f.asOf then
    .check "Der maßgebliche Bezugspunkt der Kartenzahlung liegt bis zum Bewertungszeitpunkt" true
  else premise source "Rechtlich einschlägiger Bezugspunkt der künftigen Kartenzahlung liegt nach dem Bewertungszeitpunkt" .unknown

def SurchargeCase.cardRequirements (f : SurchargeCase) : Guard :=
  .all [f.forMeans .paymentCard cardsSource, f.cardReference cardsSource, f.consumerPayment, f.chapterApplies]

def SurchargeCase.underlyingDebt (f : SurchargeCase) (source : String) : Guard :=
  premise source "Die konkrete Abrede wurde zwischen Gläubiger und Schuldner der mit dem Zahlungsweg erfüllbaren Geldschuld getroffen"
    f.relationship.underlying

def SurchargeCase.coveredUse (f : SurchargeCase) : Guard := .all [f.underlyingDebt coreSource, .any [
  f.forMeans .sepaCoreDirectDebit coreSource, f.forMeans .sepaBusinessDirectDebit businessSource,
  f.forMeans .sepaCreditTransfer transferSource, f.cardRequirements]]

def SurchargeCase.usesOtherGround (f : SurchargeCase) : Guard :=
  match f.chargedUse with
  | .independentlyChargedService service =>
    if service.isEmpty then premise coreSource "Eigenständig entlohnter Dienst muss bestimmt werden" .unknown
    else .check "Eigenständig entlohnter Dienst ist juristisch bestimmt" true
  | .mainConsideration => .check "Gegenstand ist das Entgelt für die Hauptleistung" true
  | .unknown => premise coreSource "Rechtlich einschlägiger Grund des bezeichneten Entgelts ist noch ungeklärt" .unknown
  | .disputed => premise coreSource "Rechtlich einschlägiger Grund des bezeichneten Entgelts ist streitig" .disputed
  | .means _ => .check "Entgeltabrede knüpft an die konkret bezeichnete Nutzung eines Zahlungsmittels an" false

def SurchargeCase.rules (f : SurchargeCase) : List (Branch String) :=
  let subject := f.key.clause
  let invalid (id method source : String) (gate : Guard) : Branch String :=
    finding id [source] subject (s!"Die Abrede über das Entgelt für {method} ist nach § 270a BGB unwirksam.")
      (.all [f.base source, f.underlyingDebt source, gate])
  [invalid "sepa-core-direct-debit-charge-void" "die Nutzung der SEPA-Basislastschrift" coreSource (f.forMeans .sepaCoreDirectDebit coreSource),
   invalid "sepa-business-direct-debit-charge-void" "die Nutzung der SEPA-Firmenlastschrift" businessSource (f.forMeans .sepaBusinessDirectDebit businessSource),
   invalid "sepa-credit-transfer-charge-void" "die Nutzung der SEPA-Überweisung" transferSource (f.forMeans .sepaCreditTransfer transferSource),
   finding "card-payment-must-be-a-consumer-transaction" [consumerSource, cardsSource] subject
     "Für die benannte Zahlungskarte ist die Voraussetzung eines Zahlungsvorgangs mit Verbrauchern erfüllt."
     (.all [f.base consumerSource, f.underlyingDebt consumerSource, f.forMeans .paymentCard cardsSource,
        f.cardReference consumerSource, f.consumerPayment]),
   finding "chapter-ii-applies-to-this-card-transaction" [chapterSource, cardsSource] subject
     "Kapitel II ist für genau die bezeichnete kartengebundene Zahlungsvariante rechtlich bestätigt."
     (.all [f.base chapterSource, f.underlyingDebt chapterSource, f.forMeans .paymentCard cardsSource,
        f.cardReference chapterSource, f.chapterApplies]),
   finding "covered-consumer-card-charge-void" [cardsSource, consumerSource, chapterSource] subject
     "Die Abrede über das Nutzungsentgelt für die konkret bezeichnete, unter Kapitel II fallende Kartenzahlung mit Verbrauchern ist unwirksam."
     (.all [f.base cardsSource, f.underlyingDebt cardsSource, f.cardRequirements]),
   finding "no-invalidity-under-section-270a-for-this-identified-charge"
     [coreSource, businessSource, transferSource, cardsSource, consumerSource, chapterSource] subject
     "Für dieses konkret bezeichnete Entgelt trägt § 270a keinen Unwirksamkeitsbefund."
     (.all [f.base coreSource, .deny f.coveredUse]),
   finding "identified-charge-for-a-distinct-ground" [coreSource] subject
     (s!"Für das konkrete Entgelt ist ein selbständiger Vergütungsgrund bestimmt. Ein gegebenenfalls eingeschalteter Zahlungsweg ({repr f.underlyingFunding}) wird separat geführt.")
     (.all [f.base coreSource, f.usesOtherGround])]

namespace Examples

abbrev date (year : Std.Time.Year.Offset) (month : Std.Time.Month.Ordinal) (day : Std.Time.Day.Ordinal) : Deadlines.Date :=
  Std.Time.PlainDate.ofYearMonthDayClip year month day

def key : FeeKey := ⟨"Vertrag H", "Aufschlagsabrede A", "Zahlungsvariante V", "Instrument I", "Eva", "Kuno"⟩

def transition : TransitionFacts := ⟨key.debt, date 2026 1 9, .yes⟩

def customer : CivilIdentity.TransactionFacts := ⟨key.debtor, 25,
  ⟨key.payment, 11, .yes⟩, .naturalPerson, .yes, .no, .unknown, .unknown⟩

def european : ChapterIIReview := ⟨key, 11, .yes, .yes⟩

def consumerReview : ConsumerReview := ⟨key, 11, .fromCivilIdentity customer .yes⟩

def foreignConsumerReview : ConsumerReview :=
  { consumerReview with status := .fromCivilIdentity { customer with act := ⟨"anderes Geschäft", 11, .yes⟩ } .yes }

def organizationReview : ConsumerReview :=
  { consumerReview with status := .fromCivilIdentity { customer with participant := .juridicalPerson } .yes }

def charge (basis : ChargedUse) : SurchargeCase := {
  key, asOf := 25, paymentReference := 11, agreement := ⟨"Nutzungsentgelt als Preisabrede vereinbart", 10, .yes⟩,
  legalTextApplies := .yes, transition := some transition, agreementWouldBindThisDebtorToAnIdentifiedCharge := .yes,
  relationship := .underlyingDebt, chargedUse := basis
}

def card : SurchargeCase := {
  charge (.means .paymentCard) with
  consumer := some consumerReview
  chapterII := some european
}

def branch (f : SurchargeCase) (id : String) : Guard :=
  ((f.rules.find? (·.id == id)).map (·.guard)).getD Guard.bottom

private def unresolved (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

theorem threeSepaMethodsAreIndependentFromCardConditions :
  (branch (charge (.means .sepaCoreDirectDebit)) "sepa-core-direct-debit-charge-void").established ∧
  (branch (charge (.means .sepaBusinessDirectDebit)) "sepa-business-direct-debit-charge-void").established ∧
  (branch (charge (.means .sepaCreditTransfer)) "sepa-credit-transfer-charge-void").established ∧
  (branch (charge (.means .sepaBusinessDirectDebit)) "covered-consumer-card-charge-void").established false := by decide

theorem cardSurchargeDependsOnConsumerAndChapterIIForThisTransaction :
  (branch card "covered-consumer-card-charge-void").established ∧
  (branch { card with consumer := some { consumerReview with status := .assessedForPayment .no } }
    "covered-consumer-card-charge-void").established false ∧
  (branch { card with chapterII := some { european with chapterIILegallyApplicable := .no } }
    "covered-consumer-card-charge-void").established false ∧
  unresolved (branch { card with chapterII := none } "covered-consumer-card-charge-void") ∧
  unresolved (branch { card with consumer := none } "covered-consumer-card-charge-void") := by decide

theorem neitherForeignNorOutOfTimeAssessmentsEstablishTheCardScope :
  unresolved (branch { card with chapterII := some { european with key := { key with payment := "anderer Vorgang" } } }
    "covered-consumer-card-charge-void") ∧
  unresolved (branch { card with chapterII := some { european with referenceTime := 12 } }
    "covered-consumer-card-charge-void") ∧
  unresolved (branch { card with chapterII := some { european with regulationVersionIdentifiedAndApplicable := .no } }
    "covered-consumer-card-charge-void") ∧
  unresolved (branch { card with consumer := some foreignConsumerReview } "covered-consumer-card-charge-void") := by decide

theorem usingASepaFundingRailDoesNotClassifyADistinctFee :
  (branch { charge (.independentlyChargedService "Eigenständige Vermittlung") with underlyingFunding := some .sepaCreditTransfer }
    "no-invalidity-under-section-270a-for-this-identified-charge").established ∧
  (branch (charge .mainConsideration) "no-invalidity-under-section-270a-for-this-identified-charge").established ∧
  (branch (charge (.means .other)) "no-invalidity-under-section-270a-for-this-identified-charge").established ∧
  (branch { charge (.means .sepaCreditTransfer) with relationship := .paymentServiceAgreement }
    "no-invalidity-under-section-270a-for-this-identified-charge").established ∧
  unresolved (branch (charge .unknown) "no-invalidity-under-section-270a-for-this-identified-charge") := by decide

theorem transitionalGateLooksToTheDebtAndHasAnInclusiveCalendarBoundary :
  (branch { charge (.means .sepaCoreDirectDebit) with transition := some { transition with aroseOn := date 2018 1 13 } }
    "sepa-core-direct-debit-charge-void").established ∧
  (branch { charge (.means .sepaCoreDirectDebit) with transition := some { transition with aroseOn := date 2018 1 12 } }
    "sepa-core-direct-debit-charge-void").established false ∧
  unresolved (branch { charge (.means .sepaCoreDirectDebit) with transition := some { transition with debt := "Fremde Akte" } }
    "sepa-core-direct-debit-charge-void") := by decide

private def demo (id description : String) (f : SurchargeCase) : PackageCase :=
  ⟨"ps-" ++ id, description, f.rules, some f.asOf, [], []⟩

def cases : List PackageCase := [
  demo "sepa-core" "Das vereinbarte Entgelt im Valutaverhältnis fällt gerade für die Nutzung einer SEPA-Basislastschrift an." (charge (.means .sepaCoreDirectDebit)),
  demo "sepa-business" "Für die konkret vereinbarte SEPA-Firmenlastschrift im unternehmerischen Grundverhältnis wird ein Entgelt erhoben."
    { charge (.means .sepaBusinessDirectDebit) with consumer := some { consumerReview with status := .assessedForPayment .no } },
  demo "sepa-credit" "Das im Grundverhältnis vereinbarte Nutzungsentgelt knüpft unmittelbar an eine rechtlich eingeordnete SEPA-Überweisung an."
    (charge (.means .sepaCreditTransfer)),
  demo "consumer-card-covered" "Die identifizierte Kartenzahlung betrifft Verbraucher nach konkret zugeordneter §-13-Akte. Die Anwendbarkeit von Kapitel II ist für diesen Fall bezeugt." card,
  demo "card-not-consumer" "Der konkrete Kartenzahlungsvorgang ist rechtlich ausdrücklich keinem Verbrauchervorgang zugeordnet. Zu Kapitel II liegt eine eigene Beurteilung vor."
    { card with consumer := some { consumerReview with status := .assessedForPayment .no } },
  demo "card-excluded-chapter" "Es handelt sich um eine Kartenzahlung mit Verbrauchern. Die Anwendung von Kapitel II auf genau diesen Vorgang wurde rechtlich ausdrücklich verneint."
    { card with chapterII := some { european with chapterIILegallyApplicable := .no } },
  demo "card-chapter-open" "Verbraucherstatus ist festgestellt. Für diese Kartenbeziehung liegt noch kein rechtlich zugeordneter Kapitel-II-Befund vor."
    { card with chapterII := none },
  demo "card-consumer-open" "Für die konkrete Karte liegt ein Kapitel-II-Befund vor. Die rechtlich maßgebliche Verbraucherbeteiligung bleibt offen."
    { card with consumer := none },
  demo "card-other-transaction-record" "Die Kapitel-II-Akte betrifft eine andere Zahlungsvariante. Für die bezeichnete Variante bleibt die Einordnung offen."
    { card with chapterII := some { european with key := { key with payment := "andere Kartenvariante" } } },
  demo "card-other-date" "Die EU-Einordnung wurde für einen anderen rechtlich maßgeblichen Zeitpunkt vorgenommen."
    { card with chapterII := some { european with referenceTime := 12 } },
  demo "card-eu-version-open" "Die herangezogene EU-Fassung ist für diesen Zahlungsvorgang rechtlich noch nicht bestätigt."
    { card with chapterII := some { european with regulationVersionIdentifiedAndApplicable := .unknown } },
  demo "card-foreign-consumer-act" "Die §-13-Akte bezieht sich auf ein anderes Geschäft derselben Person. Ob Verbraucher an der konkreten Kartenzahlung beteiligt sind, bleibt offen."
    { card with consumer := some foreignConsumerReview },
  demo "card-juridical-debtor" "Die geschäftsbezogen geprüfte allein maßgebliche Person wird als juristische Person eingeordnet."
    { card with consumer := some organizationReview },
  demo "card-future-scenario" "Die beurteilte Kartenvariante hat einen späteren maßgeblichen Zeitpunkt. Eine Aussage über die dann einschlägige Bewertungszeit bleibt offen."
    { card with asOf := 10 },
  demo "distinct-service-sepa-funding" "Das Entgelt vergütet einen rechtlich als selbständig eingeordneten Vermittlungsdienst. Auf einem Finanzierungsschritt wird eine SEPA-Überweisung verwendet."
    { charge (.independentlyChargedService "Eigenständige Vermittlung") with underlyingFunding := some .sepaCreditTransfer },
  demo "base-price-not-payment-fee" "Der Betrag ist rechtlich als Entgelt für die Hauptleistung eingeordnet."
    (charge .mainConsideration),
  demo "another-payment-means" "Der rechtlich bestimmte Zahlungsweg gehört zu keiner der vier aufgezählten Zahlungsarten."
    (charge (.means .other)),
  demo "payment-service-agreement" "Die bezeichnete SEPA-bezogene Gebühr gehört zu einem Zahlungsdiensterahmenvertrag mit dem kontoführenden Dienstleister."
    { charge (.means .sepaCreditTransfer) with relationship := .paymentServiceAgreement },
  demo "payment-relation-open" "Zahlungsart ist belegt. Ob die Gebühr im Valutaverhältnis oder in einem eigenständigen Zahlungsdienstevertrag anfällt, ist noch ungeklärt."
    { charge (.means .sepaCreditTransfer) with relationship := .unknown },
  demo "charge-ground-open" "Auf welchen rechtlich einschlägigen Zahlungsweg oder Dienst sich das unterschriebene Entgelt bezieht, bleibt offen."
    (charge .unknown),
  demo "no-fee-clause" "Die konkrete SEPA-Zahlungsvariante ist bestimmt. Es wurde ausdrücklich keine den Schuldner zu einem Aufschlag verpflichtende Abrede getroffen."
    { charge (.means .sepaCoreDirectDebit) with agreementWouldBindThisDebtorToAnIdentifiedCharge := .no },
  demo "transition-inclusive" "Das zugrunde liegende Schuldverhältnis entstand rechtlich am 13. Januar 2018. Die ausdrücklich vereinbarte Entgeltklausel betrifft eine SEPA-Basislastschrift."
    { charge (.means .sepaCoreDirectDebit) with transition := some { transition with aroseOn := date 2018 1 13 } },
  demo "transition-preceding-day" "Das zugrunde liegende Schuldverhältnis entstand am 12. Januar 2018. Die Überweisung wurde später abgewickelt."
    { charge (.means .sepaCreditTransfer) with transition := some { transition with aroseOn := date 2018 1 12 } },
  demo "transition-date-open" "Zu einer anderen Schuld liegt bereits ein Entstehungsdatum vor. Der für diese Entgeltklausel bedeutsame Vertragsbeginn ist ungeklärt."
    { charge (.means .sepaCoreDirectDebit) with transition := some { transition with debt := "Fremde Akte" } }]

end Examples

def package : Package := ⟨"payment-surcharges", "Entgelte für bargeldlose Zahlungsmittel (§ 270a BGB)", Examples.cases⟩

end GermanLegalLean.BGB.PaymentSurcharges
