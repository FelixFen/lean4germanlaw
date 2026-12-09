import GermanLegalLean.Statutes.BGB.CreditorDefault
import GermanLegalLean.Statutes.BGB.Obligations

namespace GermanLegalLean.BGB.PerformancePlaceAndTime

open CreditorDefault (PerformanceEvent)
open Obligations (Datum)
open PerformanceBreach (Occurrence Record)

abbrev defaultPlace := "bgb.269.1.1.debtors-domicile-at-inception"
abbrev tradingPlace := "bgb.269.2.1.debtors-business-location"
abbrev shippingCosts := "bgb.269.3.1.shipping-costs-alone-do-not-determine-place"
abbrev transmitMoney := "bgb.270.1.1.money-transmission-to-creditor"
abbrev tradingRecipient := "bgb.270.2.1.creditors-business-location"
abbrev shiftedExpenses := "bgb.270.3.1.creditor-bears-additional-costs-caused-by-move"
abbrev shiftedRisk := "bgb.270.3.1.creditor-bears-transmission-risk-increased-by-move"
abbrev locationUnaffected := "bgb.270.4.1.performance-place-rules-remain-applicable"
abbrev immediate := "bgb.271.1.1.immediate-demand-and-performance"
abbrev noEarlierClaim := "bgb.271.2.1.no-demand-before-determined-time-in-doubt"
abbrev permittedEarly := "bgb.271.2.1.early-performance-permitted-in-doubt"
abbrev noInterestDeduction := "bgb.272.1.no-interim-interest-deduction"

structure Case where
  key : CreditorDefault.Performance
  created : Occurrence
  asOf : Tick
  obligationEstablished : Evidence := .unknown
  currentTextApplies : Evidence := .unknown
  deriving Repr

def Case.scope (c : Case) (source : String) : Guard := .all [c.key.scope,
  .check "Beleg der Entstehung der konkreten Verbindlichkeit ist bezeichnet" !c.created.name.isEmpty,
  c.created.observed c.asOf "Entstehung des konkret geprüften Schuldverhältnisses" [source],
  .fact "Für die konkret geprüfte Leistung ist die zugeordnete Verbindlichkeit rechtlich festgestellt" c.obligationEstablished [source],
  .fact "Der gepinnte Normenstand gilt für diese Verbindlichkeit" c.currentTextApplies [source]]

structure Site where
  person : String
  obligation : String
  assessedAt : Tick
  residence : Datum String := .unknown
  undertaking : Datum (Option String) := .unknown
  obligationFromThatBusiness : Evidence := .unknown
  deriving Repr

def Site.matches (site : Site) (c : Case) (person : String) (point : Tick) : Guard :=
  .check "Ortsbefund ist genau dieser Person, Verbindlichkeit und Zeit zugeordnet"
    (site.person == person && site.obligation == c.key.obligation && site.assessedAt == point)

def Site.domicile (s : Site) (src : String) : Guard :=
  s.residence.checked "Rechtlich erheblicher Wohnsitz ist geklärt" [src] fun name =>
    .check "Wohnsitz ist konkret bezeichnet" !name.isEmpty

def Site.businessReplaces (s : Site) (src : String) : Guard := .all [
  .fact "Verbindlichkeit ist auf dieser Seite gerade im betreffenden Gewerbebetrieb entstanden" s.obligationFromThatBusiness [src],
  s.undertaking.checked "Gewerbliche Niederlassung und ihr Ort sind geklärt" [src] fun branch => match branch with
    | none => .bottom
    | some name => .all [.check "Niederlassung ist konkret bezeichnet" !name.isEmpty, s.domicile src,
        s.residence.checked "Niederlassung liegt an einem anderen Ort als der Wohnsitz" [src] (fun home => .check
          "Ort der Niederlassung unterscheidet sich vom Wohnsitz" (home != name))]]

def Site.sameResultForOpenResidence (s : Site) (src : String) : Guard := .all [
  .fact "Verbindlichkeit ist im zugeordneten Betrieb am bezeichneten Ort entstanden" s.obligationFromThatBusiness [src],
  s.undertaking.checked "Gewerbliche Niederlassung ist am bestimmten Ort vorhanden" [src] fun branch =>
    .check "Ort der Niederlassung ist bezeichnet" (branch.any (!·.isEmpty)),
  .check "Wohnsitz ist offen. Liegt er am Niederlassungsort, führt die Grundregel an denselben Ort wie andernfalls die Sonderregel."
    (match s.residence with | .unknown => true | _ => false)]

def Site.selected (s : Site) (src : String) : Option String :=
  let replaced := s.businessReplaces src
  if replaced.established || (s.sameResultForOpenResidence src).established then s.undertaking.value?.join
  else if replaced.established false && (s.domicile src).established then s.residence.value?
  else none

inductive PlaceAssignment where
  | determined (place : String) (legallyFixed : Evidence)
  | circumstances (place : String) (legallyInferable : Evidence)
  | neither (legallyChecked : Evidence)
  | unknown | disputed
  deriving Repr

def PlaceAssignment.fixed (d : PlaceAssignment) : Option String := match d with
  | .determined name .yes | .circumstances name .yes => if name.isEmpty then none else some name
  | _ => none

structure PlaceFacts where
  case : Case
  basis : PlaceAssignment := .unknown
  debtorAtInception : Site
  shippingAddress : Option String := none
  debtorAssumedShippingCosts : Evidence := .unknown
  deriving Repr

def PlaceFacts.defaultScope (f : PlaceFacts) : Guard := .all [f.case.scope defaultPlace,
  f.debtorAtInception.matches f.case f.case.key.debtor f.case.created.atTime,
  .fact "Leistungsort weder bestimmt noch aus Umständen einschließlich der Natur des Schuldverhältnisses zu entnehmen"
    (match f.basis with
    | .neither checked => checked
    | .determined _ fixed | .circumstances _ fixed => if fixed == .yes then .no else .unknown
    | .unknown => .unknown | .disputed => .disputed) [defaultPlace]]

def PlaceFacts.location (f : PlaceFacts) : Option String :=
  if !(f.case.scope defaultPlace).established then none
  else match f.basis.fixed with
    | some selected => some selected
    | none => if f.defaultScope.established then f.debtorAtInception.selected tradingPlace else none

private def branch (id subject outcome : String) (refs : List String) (g : Guard)
    (time : Option Tick := none) : Branch String := ⟨id,refs,subject,outcome,g,if g.established then time else none⟩

def PlaceFacts.rules (f : PlaceFacts) : List (Branch String) :=
  let business := f.debtorAtInception.businessReplaces tradingPlace
  let subject := f.case.key.subject
  let residence := f.debtorAtInception.residence.value?.getD "offen"
  let establishment := f.debtorAtInception.undertaking.value?.join.getD "offen"
  [branch "origin-domicile-is-performance-place" subject s!"Leistung am Wohnsitz des Schuldners bei Entstehung des Schuldverhältnisses ({residence})."
    [defaultPlace] (.all [f.defaultScope,f.debtorAtInception.domicile defaultPlace,.deny business]),
   branch "business-site-replaces-debtors-domicile" subject s!"Die festgestellte andere gewerbliche Niederlassung ({establishment}) tritt an die Stelle des Wohnsitzes."
    [tradingPlace] (.all [f.defaultScope,business]),
   branch "business-performance-location-in-both-residence-alternatives" subject
     s!"Leistung hat bei bekanntem Betrieb in beiden Wohnsitzalternativen an seinem Sitz ({establishment}) zu erfolgen."
     [defaultPlace,tradingPlace] (.all [f.defaultScope,f.debtorAtInception.sameResultForOpenResidence tradingPlace]),
   branch "shipping-costs-alone-do-not-assign-performance-place" subject
     "Die Kostenübernahme allein bestimmt den Versandempfangsort für diese Verbindlichkeit nicht zum Leistungsort."
     [shippingCosts] (.all [f.case.scope shippingCosts,
       .check "Versandempfangsort bezeichnet" (f.shippingAddress.any (!·.isEmpty)),
       .fact "Der Schuldner hat für genau diese Leistung die Versandkosten übernommen" f.debtorAssumedShippingCosts [shippingCosts]])]

structure ChangeOfSeat where
  original : Site
  moved : Occurrence
  changeDeterminedForThisDebt : Evidence := .unknown
  additionalCostCausedByChange : Evidence := .unknown
  excessCostInCents : Option Nat := none
  riskIncreasedThroughChange : Evidence := .unknown
  deriving Repr

structure TransmissionFacts where
  debtorPlace : PlaceFacts
  forMoneyDebt : Evidence := .unknown
  legalDoubtAsToTransmission : Evidence := .unknown
  creditorNow : Site
  moves : Record ChangeOfSeat := {}
  deriving Repr

def TransmissionFacts.case (f : TransmissionFacts) : Case := f.debtorPlace.case

def TransmissionFacts.gate (f : TransmissionFacts) (source : String) : Guard := .all [f.case.scope source,
  .fact "Diese Verbindlichkeit ist eine Geldschuld" f.forMoneyDebt [source],
  .fact "Zweifelsregel zur Übermittlung gilt für diese Geldschuld" f.legalDoubtAsToTransmission [source],
  f.creditorNow.matches f.case f.case.key.creditor f.case.asOf]

def TransmissionFacts.destination (f : TransmissionFacts) : Option String :=
  if (f.gate transmitMoney).established then f.creditorNow.selected tradingRecipient else none

def ChangeOfSeat.applies (change : ChangeOfSeat) (f : TransmissionFacts) : Guard := .all [
  f.gate shiftedRisk,
  .check "Historischer und aktueller Ortsbefund gehören demselben Gläubiger und derselben Verbindlichkeit an"
    (change.original.person == f.case.key.creditor && change.original.obligation == f.case.key.obligation &&
      f.case.created.atTime ≤ change.original.assessedAt && change.original.assessedAt < change.moved.atTime),
  change.moved.observed f.case.asOf "Wechsel des Gläubigerorts" [shiftedRisk,shiftedExpenses],
  .check "Wechsel liegt nach Entstehung dieser Geldschuld" (f.case.created.atTime < change.moved.atTime),
  .fact "Der bezeichnete Wechsel von Wohnsitz oder Niederlassung ist für diese Forderung rechtlich festgestellt"
    change.changeDeterminedForThisDebt [shiftedRisk,shiftedExpenses],
  match change.original.selected tradingRecipient, f.destination with
  | some earlier, some current => .check "Der maßgebliche Ort der Übermittlung hat gewechselt" (earlier != current)
  | _, _ => .fact "Bisheriges und neues Ziel der Übermittlung sind rechtlich ermittelt" .unknown [shiftedRisk,shiftedExpenses]]

def TransmissionFacts.rules (f : TransmissionFacts) : List (Branch String) :=
  let subject := f.case.key.subject
  let business := f.creditorNow.businessReplaces tradingRecipient
  let transfer := Guard.all [f.gate transmitMoney,
    .any [business,.all [.deny business,f.creditorNow.domicile transmitMoney],
      f.creditorNow.sameResultForOpenResidence tradingRecipient]]
  let change (source : String) (extra : ChangeOfSeat → Guard) :=
    f.moves.guard "Weiterer einschlägiger Gläubigerortswechsel, der diese Wirkung auslöst" [source]
      (fun m => .all [m.applies f,extra m])
  let costs := f.moves.selected.bind (·.excessCostInCents)
  let shifted := change shiftedRisk fun m =>
    .fact "Übermittlungsgefahr ist durch genau diesen Gläubigerortswechsel gestiegen" m.riskIncreasedThroughChange [shiftedRisk]
  [branch "money-to-creditor-at-debtors-baseline-cost-and-risk" subject
      s!"Die Geldschuld ist an den Gläubiger zu übermitteln. Ziel der Übermittlung ist {f.destination.getD "offen"}. Die Grundregel weist dem Schuldner Kosten und Gefahr zu."
      [transmitMoney] transfer,
   branch "debtor-retains-transmission-risk-after-move-review" subject
      "Die Gefahr der Übermittlung verbleibt nach der Prüfung eines möglichen Gläubigerortswechsels beim Schuldner."
      [transmitMoney,shiftedRisk] (.all [transfer,.deny shifted]),
   branch "creditor-business-site-as-money-destination" subject s!"Die gewerbliche Niederlassung des Gläubigers ist Übermittlungsziel ({f.destination.getD "offen"})."
      [tradingRecipient] (.all [f.gate tradingRecipient,business]),
   branch "business-money-destination-in-both-residence-alternatives" subject
      s!"Bei bekannter Niederlassung führen beide Wohnsitzalternativen zum Übermittlungsziel {f.destination.getD "offen"}."
      [transmitMoney,tradingRecipient] (.all [f.gate transmitMoney,f.creditorNow.sameResultForOpenResidence tradingRecipient]),
   branch "creditor-bears-only-the-caused-additional-expense" subject
      s!"Der Gläubiger trägt die durch den Ortswechsel verursachten Mehrkosten ({(costs.map (fun v => s!"{v} Cent")).getD "Betrag offen"})."
      [shiftedExpenses] (change shiftedExpenses fun m => .all [
        .fact "Die Mehrkosten entstanden infolge des bezeichneten Gläubigerwechsels" m.additionalCostCausedByChange [shiftedExpenses],
        match m.excessCostInCents with | some amount => .check "Nachgewiesene Mehraufwendungen sind positiv" (0 < amount) | none => .top]),
   branch "creditor-bears-the-transmission-risk-increased-by-move" subject
      "Die durch den Gläubigerortswechsel erhöhte Übermittlungsgefahr fällt für diesen Vorgang dem Gläubiger zu. Die Grundregel über die Gefahrtragung tritt insoweit zurück."
      [shiftedRisk,transmitMoney] shifted,
   branch "performance-location-determined-independently-from-money-destination" subject
      s!"Der Leistungsort wird eigenständig beurteilt. Der ermittelte Ort lautet {f.debtorPlace.location.getD "offen"}."
      [locationUnaffected] (.all [f.case.scope locationUnaffected,.fact "Die Leistung ist als Geldschuld eingeordnet" f.forMoneyDebt [locationUnaffected]])]

inductive TimeAssignment where
  | fixed (time : Tick) (effective : Evidence)
  | inferredFromCircumstances (time : Tick) (legallyFixed : Evidence)
  | neither (legallyChecked : Evidence)
  | unknown | disputed
  deriving Repr

structure TimeFacts where
  case : Case
  assignment : TimeAssignment := .unknown
  doubtAppliesToEarlyPerformance : Evidence := .unknown
  deriving Repr

def TimeFacts.noTime (f : TimeFacts) : Guard := .all [f.case.scope immediate,
  .fact "Leistungszeit weder bestimmt noch aus Umständen zu entnehmen"
    (match f.assignment with
    | .neither checked => checked
    | .fixed _ effective | .inferredFromCircumstances _ effective => if effective == .yes then .no else .unknown
    | .unknown => .unknown | .disputed => .disputed) [immediate]]

def TimeFacts.dueAt (f : TimeFacts) : Option Tick :=
  if !(f.case.scope noEarlierClaim).established then none else
  match f.assignment with
  | .fixed t .yes | .inferredFromCircumstances t .yes => if f.case.created.atTime ≤ t then some t else none
  | .neither .yes => some f.case.created.atTime
  | _ => none

def TimeFacts.early (f : TimeFacts) (atTime : Tick) (source : String) : Guard := .all [f.case.scope source,
  .check "Der frühere Zeitpunkt wird innerhalb des konkreten Schuldverhältnisses beurteilt"
    (f.case.created.atTime ≤ atTime && atTime ≤ f.case.asOf),
  match f.dueAt with
  | some due => .check s!"Geprüfter Zeitpunkt t={atTime} liegt vor Fälligkeit t={due}" (atTime < due)
  | none => .fact "Zeit der bestimmten Fälligkeit lässt sich für diese Verbindlichkeit nicht bestätigen" .unknown [source]]

def TimeFacts.rules (f : TimeFacts) : List (Branch String) :=
  let subject := f.case.key.subject
  let early (source : String) := Guard.all [f.early f.case.asOf source,
    .fact "Zweifelsregel gilt für die zeitlichen Rechte beider Parteien" f.doubtAppliesToEarlyPerformance [source]]
  [branch "creditor-may-demand-immediately" subject "Der Gläubiger darf die Leistung vom Zeitpunkt der Entstehung an verlangen."
    [immediate] f.noTime (some f.case.created.atTime),
   branch "debtor-may-perform-immediately" subject "Der Schuldner darf ab Entstehung des Schuldverhältnisses sofort leisten."
    [immediate] f.noTime (some f.case.created.atTime),
   branch "creditor-may-not-demand-before-fixed-time" subject "Der Gläubiger darf vor dem bestimmten Zeitpunkt keine Leistung verlangen."
    [noEarlierClaim] (early noEarlierClaim),
   branch "debtor-may-perform-before-fixed-time" subject "Der Schuldner darf im geprüften Zweifelsfall bereits vor dem bestimmten Zeitpunkt leisten."
    [permittedEarly] (early permittedEarly)]

structure EarlySettlement where
  timing : TimeFacts
  payment : PerformanceEvent
  nonInterestBearing : Evidence := .unknown
  deriving Repr

def EarlySettlement.rule (f : EarlySettlement) : Branch String :=
  let c := f.timing.case
  branch "no-interim-interest-deduction-for-early-settlement" c.key.subject
    "Der Schuldner darf bei der früheren Zahlung dieser unverzinslichen Schuld keinen Abzug wegen der Zwischenzinsen vornehmen."
    [noInterestDeduction] (.all [f.timing.early f.payment.event.atTime noInterestDeduction,
      f.payment.bound c.key c.asOf "Schuldner hat genau diese Verbindlichkeit vorzeitig bezahlt" noInterestDeduction,
      .fact "Die bezahlte konkrete Schuld ist unverzinslich" f.nonInterestBearing [noInterestDeduction]])
    (some f.payment.event.atTime)

namespace Examples

def key : CreditorDefault.Performance := ⟨"Vertrag T","Zahlung Z","Forderung aus T","Schuldner S","Gläubiger G"⟩
def legalCase : Case := ⟨key,⟨"Entstehung der Verbindlichkeit",10,.yes⟩,32,.yes,.yes⟩
def seat : Site := ⟨key.debtor,key.obligation,10,.found "Ulm",.found none,.no⟩
def shop : Site := { seat with undertaking := .found (some "Neu-Ulm"), obligationFromThatBusiness := .yes }
def venue : PlaceFacts := ⟨legalCase,.neither .yes,seat,some "Stuttgart",.yes⟩
def currentReceiver : Site := ⟨key.creditor,key.obligation,legalCase.asOf,.found "Mannheim",.found (some "Heidelberg"),.yes⟩
def formerReceiver : Site := { currentReceiver with assessedAt := 10, undertaking := .found (some "Worms") }
def move : ChangeOfSeat := ⟨formerReceiver,⟨"Verlegung der Niederlassung",20,.yes⟩,.yes,.yes,some 2100,.yes⟩
def transmission : TransmissionFacts := ⟨venue,.yes,.yes,currentReceiver,⟨some move,.yes⟩⟩
def term : TimeFacts := ⟨legalCase,.fixed 50 .yes,.yes⟩
def payment : PerformanceEvent := ⟨key,⟨"Zugeordnete Zahlung",24,.yes⟩,.yes⟩
def earlyPayment : EarlySettlement := ⟨term,payment,.yes⟩

private def status (branches : List (Branch String)) (id : String) (support : Bool := true) : Bool :=
  branches.any fun view => view.id == id && view.guard.established support

theorem inceptionAndActualBusinessConnectionDetermineTheFallbackLocation :
  venue.location = some "Ulm" ∧
  ({ venue with debtorAtInception := shop } : PlaceFacts).location = some "Neu-Ulm" ∧
  ({ venue with debtorAtInception := { shop with residence := .unknown } } : PlaceFacts).location = some "Neu-Ulm" ∧
  ({ venue with debtorAtInception := { shop with residence := .disputed } } : PlaceFacts).location.isNone ∧
  ({ venue with debtorAtInception := { shop with assessedAt := 19 } } : PlaceFacts).location.isNone ∧
  ({ venue with basis := .circumstances "Heidenheim" .yes } : PlaceFacts).location = some "Heidenheim" ∧
  ({ venue with basis := .unknown } : PlaceFacts).location.isNone ∧
  status venue.rules "shipping-costs-alone-do-not-assign-performance-place" := by decide

theorem changingTheDestinationDoesNotChangeThePlaceOfPerformance :
  transmission.destination = some "Heidelberg" ∧
  ({ transmission with creditorNow := { currentReceiver with residence := .unknown } } : TransmissionFacts).destination = some "Heidelberg" ∧
  transmission.debtorPlace.location = some "Ulm" ∧
  status transmission.rules "creditor-bears-only-the-caused-additional-expense" ∧
  status transmission.rules "creditor-bears-the-transmission-risk-increased-by-move" ∧
  status transmission.rules "debtor-retains-transmission-risk-after-move-review" false ∧
  status ({ transmission with moves := ⟨none,.yes⟩ } : TransmissionFacts).rules
    "debtor-retains-transmission-risk-after-move-review" ∧
  !(status ({ transmission with moves := {} } : TransmissionFacts).rules
    "debtor-retains-transmission-risk-after-move-review") ∧
  status ({ transmission with moves := ⟨some { move with riskIncreasedThroughChange := .no },.yes⟩ } : TransmissionFacts).rules
    "creditor-bears-the-transmission-risk-increased-by-move" false ∧
  status ({ transmission with moves := ⟨some { move with moved := ⟨"Kein nachträglicher Wechsel",9,.yes⟩ },.yes⟩ } : TransmissionFacts).rules
    "creditor-bears-only-the-caused-additional-expense" false := by decide

theorem performanceCanPrecedeDemandAndEarlyMoneyPaymentDoesNotPermitARebate :
  status term.rules "creditor-may-not-demand-before-fixed-time" ∧
  status term.rules "debtor-may-perform-before-fixed-time" ∧
  status ({ term with assignment := .neither .yes } : TimeFacts).rules "creditor-may-demand-immediately" ∧
  earlyPayment.rule.supported ∧
  ({ earlyPayment with nonInterestBearing := .no } : EarlySettlement).rule.guard.established false ∧
  ({ earlyPayment with timing := { term with assignment := .fixed 24 .yes } } : EarlySettlement).rule.guard.established false ∧
  !({ earlyPayment with timing := { term with assignment := .unknown } } : EarlySettlement).rule.supported := by decide

private def sample (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"performance-place-time-" ++ id,description,findings,some legalCase.asOf,[],[]⟩

def cases : List PackageCase := [
  sample "residence" "Der Vertrag hat keinen anderen Leistungsort. Der Schuldner wohnt bei Entstehung in Ulm und zahlt die Versandkosten nach Stuttgart." venue.rules,
  sample "business" "Die Verbindlichkeit entstand im Gewerbebetrieb am anderen Ort der damaligen Niederlassung."
    ({ venue with debtorAtInception := shop } : PlaceFacts).rules,
  sample "unknown-residence-known-business" "Der Wohnsitz ist offen. Beide rechtlichen Zuordnungen ergeben den feststehenden Ort der gewerblichen Niederlassung."
    ({ venue with debtorAtInception := { shop with residence := .unknown } } : PlaceFacts).rules,
  sample "foreign-seat-at-later-date" "Die geprüfte Niederlassung ist erst aus einer späteren Ortsaufnahme bekannt. Der ursprüngliche Leistungsort bleibt offen."
    ({ venue with debtorAtInception := { shop with assessedAt := 19 } } : PlaceFacts).rules,
  sample "circumstances" "Ein maßgeblicher Leistungsort ergibt sich bereits wirksam aus dem konkreten Schuldverhältnis."
    ({ venue with basis := .circumstances "Heidenheim" .yes } : PlaceFacts).rules,
  sample "money-different-business" "Die Geldschuld ist zum Gläubiger im anderen Ort seiner Niederlassung zu übermitteln. Verlegung nach Entstehung löst weitere Kosten und erhöhte Gefahr aus."
    transmission.rules,
  sample "money-home" "Der Gläubiger hat keine einschlägige gewerbliche Niederlassung. Ziel der Übermittlung ist sein Wohnsitz."
    ({ transmission with creditorNow := { currentReceiver with undertaking := .found none, obligationFromThatBusiness := .no }, moves := ⟨none,.yes⟩ } : TransmissionFacts).rules,
  sample "money-known-business-residence-open" "Der Wohnsitz des Gläubigers ist unbekannt. Die Verbindlichkeit entstand in der konkret bezeichneten Niederlassung."
    ({ transmission with creditorNow := { currentReceiver with residence := .unknown } } : TransmissionFacts).rules,
  sample "unknown-change" "Der Gläubigerort ist ermittelt. Ein möglicher früherer Ortswechsel und seine Gefahrfolgen sind noch ungeklärt."
    ({ transmission with moves := {} } : TransmissionFacts).rules,
  sample "money-costs-without-risk-increase" "Der Wechsel des Gläubigers verursachte Mehrkosten, ohne die konkrete Übermittlungsgefahr zu erhöhen."
    ({ transmission with moves := ⟨some { move with riskIncreasedThroughChange := .no },.yes⟩ } : TransmissionFacts).rules,
  sample "money-before-incurrence" "Die Verlegung des Gläubigerorts lag vor der Entstehung der Geldschuld."
    ({ transmission with moves := ⟨some { move with moved := ⟨"Bei Leistung bereits bekannte Adresse",9,.yes⟩ },.yes⟩ } : TransmissionFacts).rules,
  sample "immediate" "Eine bestimmte Leistungszeit ist auch aus den Umständen nicht zu entnehmen." ({ term with assignment := .neither .yes } : TimeFacts).rules,
  sample "unequal-early-rights" "Am Bewertungszeitpunkt besteht noch keine Fälligkeit. Der Schuldner darf bereits leisten." term.rules,
  sample "doubt-unproved" "Die Fälligkeit steht zwar fest. Die Voraussetzungen der Zweifelsregel zur vorzeitigen Erfüllung sind offen."
    ({ term with doubtAppliesToEarlyPerformance := .unknown } : TimeFacts).rules,
  sample "early-uninterest-bearing" "Die unverzinsliche konkrete Schuld wurde vor dem Zeitpunkt der Fälligkeit bezahlt." [earlyPayment.rule],
  sample "on-due-date" "Die Zahlung ist erfolgt, aber erst am festgestellten Fälligkeitstag." [({ earlyPayment with timing := { term with assignment := .fixed 24 .yes } } : EarlySettlement).rule],
  sample "early-time-open" "Die Zahlung der unverzinslichen Schuld ist belegt. Der Zeitpunkt der Fälligkeit bleibt offen." [({ earlyPayment with timing := { term with assignment := .unknown } } : EarlySettlement).rule]]

end Examples

def package : Package := ⟨"performance-place-and-time", "Leistungsort, Geldübermittlung und Leistungszeit (§§ 269–272 BGB ohne § 271a)", Examples.cases⟩

end GermanLegalLean.BGB.PerformancePlaceAndTime
