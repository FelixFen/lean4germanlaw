import GermanLegalLean.Statutes.BGB.ServiceContracts

namespace GermanLegalLean.BGB.WorkContracts

open AvoidanceGrounds (Moment Observation)
open Obligations (Datum)
open ServiceContracts (AmountTerm FeeAgreement TariffReview FeeAmount)

abbrev makeSource := "bgb.631.1.1.contractor-owes-promised-work"
abbrev feeSource := "bgb.631.1.1.customer-owes-agreed-remuneration"
abbrev resultSource := "bgb.631.2.1.production-modification-or-other-promised-result"
abbrev impliedSource := "bgb.632.1.1.work-customarily-expected-only-against-remuneration"
abbrev tariffSource := "bgb.632.2.1.tariff-determines-undetermined-remuneration"
abbrev customarySource := "bgb.632.2.1.customary-remuneration-where-no-tariff"
abbrev estimateSource := "bgb.632.3.1.estimate-in-doubt-unremunerated"

def fact (source label : String) (e : Evidence) : Guard := .fact label e [source]

def gap (source label : String) : Guard := fact source label .unknown

structure WorkRef where
  id : String
  contractor : String
  customer : String
  work : String
  deriving Repr, BEq

def WorkRef.subject (r : WorkRef) : String := r.id ++ " · " ++ r.work

def WorkRef.identified (r : WorkRef) : Guard :=
  .check "Werkvorhaben, beteiligter Unternehmer und Besteller sind bezeichnet"
    (!r.id.isEmpty && !r.contractor.isEmpty && !r.customer.isEmpty && !r.work.isEmpty && r.contractor != r.customer)

structure Review where
  ref : WorkRef
  asOf : Moment
  concluded : Observation := .unknown
  contractBetweenTheseParties : Evidence := .unknown
  legallyClassifiedAsWorkContract : Evidence := .unknown
  pinnedSectionsApply : Evidence := .unknown
  deriving Repr

def Review.scope (r : Review) (source : String) : Guard := .all [
  r.ref.identified,
  r.concluded.seen r.asOf "Der bezeichnete Vertrag wurde geschlossen" [source],
  .fact "Der konkrete Vertrag ist zwischen diesem Unternehmer und diesem Besteller zustande gekommen"
    r.contractBetweenTheseParties [source],
  .fact "Der konkret bezeichnete Vertrag ist als Werkvertrag rechtlich eingeordnet" r.legallyClassifiedAsWorkContract [source],
  .fact "Die gepinnte Normfassung ist auf den jeweiligen Vorgang anwendbar" r.pinnedSectionsApply [source]]

def Review.inCase (r : Review) (ref : WorkRef) (source : String) : Guard := .all [
  r.scope source, .check "Befund betrifft genau diesen Werkvertrag mit beiden Parteien und diesem Werk" (ref == r.ref)]

def Review.onOrAfterConclusion (r : Review) (event : Observation) (source : String) : Guard :=
  match r.concluded.when?,event.when? with
  | some concluded,some t => .check "Der Vorgang liegt beim oder nach dem maßgeblichen Vertragsschluss"
      (concluded.noLaterThan t)
  | _,_ => gap source "Vorgang und Vertragsschluss sind zeitlich zugeordnet"

inductive ResultKind where
  | productionOfThing (thing : String)
  | alterationOfThing (thing : String)
  | otherResultOfWork (specifiedSuccess : String)
  | mereServices | unknown | disputed
  deriving Repr

def ResultKind.compatible : ResultKind → Guard
  | .productionOfThing thing => .check "Die herzustellende Sache ist bezeichnet" !thing.isEmpty
  | .alterationOfThing thing => .check "Die zu verändernde Sache ist bezeichnet" !thing.isEmpty
  | .otherResultOfWork success => .check "Der durch Arbeit oder Dienstleistung geschuldete Erfolg ist bezeichnet" !success.isEmpty
  | .mereServices => fact resultSource "Für diese Vereinbarung ist ein bestimmter Erfolg geschuldet" .no
  | .unknown => gap resultSource "Einordnung als Herstellung, Veränderung oder anderer geschuldeter Erfolg ist geprüft"
  | .disputed => fact resultSource "Einordnung des vertraglich geschuldeten Erfolgs ist streitig" .disputed

structure Promise where
  ref : WorkRef
  result : ResultKind
  promisedPreciselyThisResult : Evidence := .unknown
  deriving Repr

def Promise.canBeSubject (p : Promise) (r : Review) : Guard := .all [
  r.ref.identified,
  .check "Geprüfter Erfolg ist genau dem bezeichneten Werk zugeordnet" (p.ref == r.ref),
  fact resultSource "Der gepinnte Wortlaut ist für die Einordnung anwendbar" r.pinnedSectionsApply,
  p.result.compatible]

def Promise.owed (p : Promise) (r : Review) : Guard := .all [
  r.inCase p.ref makeSource,p.canBeSubject r,
  fact makeSource "Der Unternehmer hat die Herstellung genau dieses Werkerfolgs versprochen"
    p.promisedPreciselyThisResult]

structure FeeExpectation where
  ref : WorkRef
  circumstances : String
  reasonablyOnlyExpectedAgainstPayment : Evidence := .unknown
  deriving Repr

def FeeExpectation.applies (e : FeeExpectation) (r : Review) : Guard := .all [
  r.inCase e.ref impliedSource,
  .check "Für dieses Werk sind die maßgeblichen Umstände bezeichnet" !e.circumstances.isEmpty,
  fact impliedSource "Die Herstellung genau dieses Werkes ist unter den bezeichneten Umständen nur gegen Vergütung zu erwarten"
    e.reasonablyOnlyExpectedAgainstPayment]

structure PricingReview where
  ref : WorkRef
  agreement : FeeAgreement
  expectation : Option FeeExpectation := none
  amountIfImplied : AmountTerm := .unknown
  tariff : TariffReview := .unknown
  customaryCents : Datum Nat := .unknown
  customaryCentsMatchThisWork : Evidence := .unknown
  deriving Repr

def PricingReview.expressOwed (p : PricingReview) (r : Review) : Guard := .all [
  r.inCase p.ref feeSource,
  match p.agreement with
  | .express id _ effective => .all [
    .check "Die Vergütungsabrede ist bezeichnet" !id.isEmpty,
    fact feeSource "Der Besteller hat eine Vergütung für genau dieses Werk wirksam vereinbart" effective]
  | .noExpressTerm .yes | .gratuitous .yes => .bottom
  | .disputed | .gratuitous .disputed | .noExpressTerm .disputed =>
    fact feeSource "Vereinbarung einer Vergütung für dieses Werk ist streitig" .disputed
  | _ => gap feeSource "Eine wirksame Vergütungsabrede für dieses Werk ist geprüft"]

def PricingReview.implied (p : PricingReview) (r : Review) : Guard := .all [
  r.inCase p.ref impliedSource,
  (match p.agreement with
   | .noExpressTerm absent =>
     fact impliedSource "Eine Vergütungs- oder Unentgeltlichkeitsabrede fehlt nach der Prüfung" absent
   | .express _ _ .yes | .gratuitous .yes => .bottom
   | .disputed | .gratuitous .disputed | .express _ _ .disputed =>
     fact impliedSource "Eine einschlägige Vergütungsabrede ist streitig" .disputed
   | _ => gap impliedSource "Vorliegen einer Vergütungs- oder Unentgeltlichkeitsabrede ist geprüft"),
  match p.expectation with
  | some reviewed => reviewed.applies r
  | none => gap impliedSource "Umstände für die Vergütungserwartung dieses Werkes sind geprüft"]

def PricingReview.amountUnspecified (p : PricingReview) (r : Review) (source : String) : Guard :=
  match p.agreement with
  | .express _ amount _ => .all [p.expressOwed r,amount.missingFromAgreement source]
  | .noExpressTerm .yes => .all [p.implied r,p.amountIfImplied.missingFromAgreement source]
  | .gratuitous .yes => .bottom
  | .disputed => fact source "Wirksamkeit oder Inhalt der Vergütungsabrede ist streitig" .disputed
  | _ => gap source "Die Parteien haben eine Vergütung vereinbart oder gelten als einig. Ihre Höhe ist geprüft."

def PricingReview.byTariff (p : PricingReview) (r : Review) : Guard := .all [
  p.amountUnspecified r tariffSource,
  match p.tariff with
  | .applicable authority amount applies => .all [
    .check "Die Taxe ist identifiziert" !authority.isEmpty,
    fact tariffSource "Die rechtlich einschlägige Taxe erfasst dieses Werk nach Art, Umfang und Zeitraum" applies,
    amount.checked "Betrag der taxmäßigen Vergütung" [tariffSource] (fun n =>
      fact tariffSource s!"Taxe bestimmt eine Vergütung von {n} Cent" .yes)]
  | .absent .yes => .bottom
  | .disputed => fact tariffSource "Bestehen einer einschlägigen Taxe ist streitig" .disputed
  | _ => gap tariffSource "Anwendbarkeit der Taxe und Betrag sind geprüft"]

def PricingReview.byCustom (p : PricingReview) (r : Review) : Guard := .all [
  p.amountUnspecified r customarySource,
  (match p.tariff with
   | .absent absent => fact customarySource "Das Fehlen einer für dieses Werk einschlägigen Taxe ist festgestellt" absent
   | .applicable _ _ .yes => .bottom
   | .disputed => fact customarySource "Bestehen einer einschlägigen Taxe ist streitig" .disputed
   | _ => gap customarySource "Das Fehlen einer für dieses Werk einschlägigen Taxe ist geprüft"),
  fact customarySource "Die ermittelte übliche Vergütung betrifft dieses Werk nach Art und Umfang" p.customaryCentsMatchThisWork,
  p.customaryCents.checked "Betrag der üblichen Vergütung" [customarySource] (fun n =>
    fact customarySource s!"Übliche Vergütung beträgt {n} Cent" .yes)]

def PricingReview.amount (p : PricingReview) (r : Review) : Option FeeAmount :=
  match p.agreement,p.amountIfImplied,p.tariff with
  | .express _ (.agreed (.found cents) .yes) _,_,_ =>
    if (p.expressOwed r).established then some (.express cents) else none
  | .noExpressTerm .yes,.agreed (.found cents) .yes,_ =>
    if (p.implied r).established then some (.implied cents) else none
  | _,_,.applicable _ (.found cents) .yes =>
    if (p.byTariff r).established then some (.byTariff cents) else none
  | _,_,.absent .yes =>
    if (p.byCustom r).established then p.customaryCents.value?.map .byCustom else none
  | _,_,_ => none

structure EstimateReview where
  ref : WorkRef
  id : String
  actuallyPrepared : Observation := .unknown
  isCostEstimateForThisWork : Evidence := .unknown
  doubtAfterInterpretingTheEstimateArrangement : ServiceContracts.DefaultQuestion := .unknown
  deriving Repr

def EstimateReview.defaultWithoutFee (e : EstimateReview) (r : Review) : Guard := .all [
  e.ref.identified,
  .check "Der Kostenanschlag betrifft dieselben Beteiligten und das bezeichnete Werkvorhaben" (e.ref == r.ref),
  fact estimateSource "Die gepinnte Normfassung ist auf diesen Kostenanschlag anwendbar" r.pinnedSectionsApply,
  .check "Der konkrete Kostenanschlag ist bezeichnet" !e.id.isEmpty,
  e.actuallyPrepared.seen r.asOf "Kostenanschlag ist erstellt" [estimateSource],
  fact estimateSource "Geprüft wird der rechtliche Kostenanschlag zu genau diesem Werk"
    e.isCostEstimateForThisWork,
  e.doubtAfterInterpretingTheEstimateArrangement.applies estimateSource
    "ob der Unternehmer eine Vergütung für diesen konkreten Kostenanschlag verlangen kann"]

def caseFor (id description : String) (r : Review) (findings : List (Branch String)) : PackageCase :=
  {id := id,description := description,findings := findings,asOf := r.asOf.tick?}

def finding (r : Review) (id : String) (sources : List String) (conclusion : String) (guard : Guard) :
    Branch String := ⟨id,sources,r.ref.subject,conclusion,guard,none⟩

namespace Examples

open Std.Time

def day (year : Int) (month : Month.Ordinal) (d : Day.Ordinal) : Moment :=
  ⟨PlainDate.ofYearMonthDayClip year month d,0⟩
def ref : WorkRef := ⟨"Werkvertrag R99","Werkstatt Noor","Deniz","Restaurierung des Instruments"⟩
def contract : Review := ⟨ref,day 2029 8 29,.occurred (day 2029 1 15),.yes,.yes,.yes⟩
def promised : Promise := ⟨ref,.alterationOfThing "Instrument I-44",.yes⟩
def expressFee : PricingReview := ⟨ref,.express "Preisabrede P-9" (.agreed (.found 184000) .yes) .yes,
  none,.unknown,.unknown,.unknown,.unknown⟩
def tariffFee : PricingReview := ⟨ref,.noExpressTerm .yes,
  some ⟨ref,"Vollständige Restaurierung durch Fachbetrieb",.yes⟩,.notDetermined .yes,
  .applicable "Einschlägige Taxe" (.found 152000) .yes,.found 160000,.yes⟩
def usualFee : PricingReview := {tariffFee with tariff := .absent .yes}
def feeUnclear : PricingReview := {tariffFee with tariff := .unknown}
def estimate : EstimateReview :=
  ⟨ref,"Anschlag A-54",.occurred (day 2029 1 10),.yes,.genuineDoubtAfterInterpretation .yes⟩
def negotiationsFailed : Review := {contract with concluded := .absent,contractBetweenTheseParties := .no}

theorem the_promised_result_and_agreed_payment_bind_the_respective_parties :
    (promised.owed contract).established = true ∧ (expressFee.expressOwed contract).established = true ∧
      (expressFee.amount contract) = some (.express 184000) ∧
      (({promised with result := .mereServices}).canBeSubject contract).established false = true ∧
      (({promised with result := .otherResultOfWork "Erfolgreiche Bergung"}).canBeSubject
        contract).established = true ∧
      (({promised with ref.customer := "Andere Person"}).owed contract).established false = true := by decide

theorem implied_payment_tariff_priority_and_open_rate_are_distinguished :
    (tariffFee.implied contract).established = true ∧
      (tariffFee.amount contract) = some (.byTariff 152000) ∧
      (tariffFee.byCustom contract).established false = true ∧
      (usualFee.amount contract) = some (.byCustom 160000) ∧
      (feeUnclear.byCustom contract).established = false ∧
      (({tariffFee with agreement := .gratuitous .yes}).implied contract).established false = true := by decide

theorem a_cost_estimate_is_unpaid_if_doubt_persists_after_interpretation :
    (estimate.defaultWithoutFee contract).established = true ∧
      (estimate.defaultWithoutFee negotiationsFailed).established = true ∧
      (({estimate with doubtAfterInterpretingTheEstimateArrangement := .otherwiseDetermined "Preisabrede für den Anschlag" .yes}).defaultWithoutFee
        contract).established false = true ∧
      (({estimate with doubtAfterInterpretingTheEstimateArrangement := .unknown}).defaultWithoutFee
        contract).established = false := by decide

private def feeCase (id title : String) (p : Promise) (f : PricingReview) : PackageCase := caseFor id title contract [
  finding contract "promised-work" [makeSource] "Versprochener Werkerfolg geschuldet" (p.owed contract),
  finding contract "qualifying-work-result" [resultSource] "Erfolg eignet sich als Gegenstand des Werkvertrags" (p.canBeSubject contract),
  finding contract "agreed-work-remuneration" [feeSource] "Besteller schuldet die vereinbarte Vergütung" (f.expressOwed contract),
  finding contract "implied-work-remuneration" [impliedSource] "Werkvergütung gilt als stillschweigend vereinbart" (f.implied contract),
  finding contract "work-remuneration-by-tariff" [tariffSource] "Bei unbestimmter Höhe ist die taxmäßige Vergütung vereinbart"
    (f.byTariff contract),
  finding contract "usual-work-remuneration" [customarySource] "Bei unbestimmter Höhe und fehlender Taxe ist die übliche Vergütung vereinbart"
    (f.byCustom contract)]

private def estimateCase (id title : String) (e : EstimateReview) (r : Review := contract) : PackageCase := caseFor id title r [
  finding r "estimate-in-doubt-without-fee" [estimateSource] "Kostenanschlag ist im verbleibenden Zweifel unentgeltlich"
    (e.defaultWithoutFee r)]

def cases : List PackageCase := [
  feeCase "WC-VERGUETUNG" "Werkunternehmer schuldet die Restaurierung und der Besteller die vereinbarte Vergütung" promised expressFee,
  feeCase "WC-ANDERER-ERFOLG" "Ein bestimmter anderer Arbeitserfolg kann Werk sein"
    {promised with result := .otherResultOfWork "Erfolgreicher Abtransport"} expressFee,
  feeCase "WC-NUR-DIENSTE" "Vereinbart ist ausschließlich eine Tätigkeit" {promised with result := .mereServices} expressFee,
  feeCase "WC-TAXE" "Bei stillschweigender Vergütung bestimmt die Taxe die offengelassene Höhe" promised tariffFee,
  feeCase "WC-UEBLICH" "Fehlende Taxe und belegter üblicher Betrag" promised usualFee,
  feeCase "WC-TAXE-OFFEN" "Anwendbarkeit einer Taxe bleibt ungeklärt" promised feeUnclear,
  estimateCase "WC-KOSTENANSCHLAG" "Bei Auslegung verbleibt Zweifel an einer Vergütung des Kostenanschlags" estimate,
  estimateCase "WC-KOSTENANSCHLAG-VERTRAG-SCHEITERT" "Kostenanschlag ist erstellt und der vorgesehene Werkvertrag kommt nicht zustande"
    estimate negotiationsFailed,
  estimateCase "WC-KOSTENANSCHLAG-ABREDE" "Der konkrete Anschlag wird nach belegter besonderer Abrede vergütet"
    {estimate with doubtAfterInterpretingTheEstimateArrangement := .otherwiseDetermined "Abrede A-5" .yes}]

end Examples

def package : Package := ⟨"work-contracts","Werkerfolg, Vergütung und Kostenanschlag nach §§ 631 und 632 BGB",Examples.cases⟩

end GermanLegalLean.BGB.WorkContracts
