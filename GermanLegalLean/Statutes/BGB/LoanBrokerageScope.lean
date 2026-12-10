import GermanLegalLean.Statutes.BGB.StartupCreditProtection

namespace GermanLegalLean.BGB.LoanBrokerageScope

open AvoidanceGrounds (Moment Observation)
open ConsumerContractScope (RoleEvidence)
open LoanObligations (LoanRef)

abbrev transactionSource := "bgb.655a.1.1.paid-consumer-financing-intermediation"
abbrev mediationSource := "bgb.655a.1.1.1.mediating-this-financing"
abbrev introductionSource := "bgb.655a.1.1.2.identifying-opportunity-for-this-financing"
abbrev assistanceSource := "bgb.655a.1.1.3.other-assistance-in-concluding-this-financing"
abbrev exceptionsSource := "bgb.655a.1.2.excepted-financing-aid"
abbrev founderSource := "bgb.655e.2.1.start-ups-are-treated-like-consumers"

def fact (src caption : String) (value : Evidence) : Guard := .fact caption value [src]
def gap (src caption : String) : Guard := fact src caption .unknown

def sameMoment (a b : Moment) : Bool := a.noLaterThan b && b.noLaterThan a

structure Reference where
  id : String
  broker : String
  loan : LoanRef
  deriving BEq, Repr

structure Event where
  name : String
  observed : Observation
  deriving Repr

def Event.seen (e : Event) (asOf : Moment) (src caption : String) : Guard :=
  .all [.check "Vorgangskennung ist angegeben" !e.name.isEmpty,e.observed.seen asOf caption [src]]

def Event.before (a b : Event) (src caption : String) (knownWhenSame : Evidence := .unknown) : Guard :=
  match a.observed.when?,b.observed.when? with
  | some left,some right =>
    if a.name == b.name then
      fact src "Zwei nacheinander geforderte Vorgänge verwenden dieselbe Kennung" .disputed
    else if sameMoment left right then fact src caption knownWhenSame
    else .check caption (left.noLaterThan right)
  | _,_ => gap src caption

def Event.consistent (events : List Event) (src : String) : Guard :=
  let observed := events.filterMap fun event => event.observed.when?.map (event.name, ·)
  if observed.any (fun (name, time) => observed.any fun (other, another) =>
      name == other && !sameMoment time another) then
    fact src "Derselben Ereigniskennung sind unterschiedliche beobachtete Zeiten zugeordnet" .disputed
  else .top

inductive Funding where
  | loan (facts : ConsumerLoanScope.Facts)
  | assistance (facts : ConsumerFinancingAidScope.Facts)
  deriving Repr

def Funding.context : Funding → ConsumerLoanScope.Context
  | .loan x => x.context
  | .assistance x => x.context

def Funding.inConsumerRole : Funding → Funding
  | .loan x => .loan {x with context.borrowerRole := .given .yes}
  | .assistance x => .assistance {x with context.borrowerRole := .given .yes}

def Funding.general (f : Funding) : Guard :=
  match f with
  | .loan x => x.general
  | .assistance x => x.baseFamily .ordinary

def Funding.immovable (f : Funding) : Guard :=
  match f with
  | .loan x => x.immovable
  | .assistance x => x.baseFamily .landRelated

def Funding.specialAidException (f : Funding) : Guard :=
  match f with
  | .loan _ => fact exceptionsSource "Die zu prüfende Ausgangsfinanzierung ist eine einschlägig ausgenommene Finanzierungshilfe" .no
  | .assistance x => .all [
    .any [x.baseFamily .ordinary,x.baseFamily .landRelated],x.hardExclusion]

def Funding.rule491a (f : Funding) (part : ConsumerLoanScope.InformationPart) : Guard :=
  let generallyCovered := match f with
    | .loan x => x.withinScope (.info part)
    | .assistance x => x.ruleFor (.information491a part)
  .all [generallyCovered,match part with
    | .preferential => match f with
      | .loan x => x.preferentialImmovable
      | .assistance _ => .bottom
    | .automated => f.general
    | _ => .top]

def Funding.rule511 (f : Funding) : Guard :=
  match f with
  | .loan x => x.withinScope .bgb511
  | .assistance x => x.ruleFor .advice511

inductive Method where
  | mediation | identifyingOpportunity | otherClosingAssistance | outside | unknown | disputed
  deriving Repr

def Method.source : Method → String
  | .mediation => mediationSource
  | .identifyingOpportunity => introductionSource
  | .otherClosingAssistance => assistanceSource
  | _ => transactionSource

def Method.included (a : Method) : Guard :=
  fact a.source "Unternehmen hat eine konkret einschlägige Tätigkeit für den Abschluss der Finanzierung übernommen"
    (match a with
     | .mediation | .identifyingOpportunity | .otherClosingAssistance => .yes
     | .outside => .no
     | .unknown => .unknown
     | .disputed => .disputed)

inductive RemunerationBasis where
  | promisedByConsumer (legallyRemunerated : Evidence)
  | promisedByAnother (identifiedPayer : String) (legallyRemunerated : Evidence)
  | free | unknown | disputed
  deriving Repr

def RemunerationBasis.paidService (p : RemunerationBasis) (ref : Reference) : Guard :=
  match p with
  | .promisedByConsumer entitled =>
    fact transactionSource "Der Verbraucher soll für die übernommene Tätigkeit eine Vergütung leisten" entitled
  | .promisedByAnother party entitled => .all [
    .check "Der vergütende Dritte ist von Verbraucher und Vermittler unterscheidbar und bestimmt"
      (!party.isEmpty && party != ref.loan.borrower && party != ref.broker),
    fact transactionSource "Dieser Dritte soll die übernommene Tätigkeit vergüten" entitled]
  | .free => fact transactionSource "Für die übernommene Tätigkeit soll Vergütung geleistet werden" .no
  | .unknown => gap transactionSource "Vergütungspflicht des Verbrauchers oder eines bestimmten Dritten"
  | .disputed => fact transactionSource "Entgeltlichkeit der übernommenen Tätigkeit ist streitig" .disputed

inductive Principal where
  | consumer (isContractingPrincipal : Evidence)
  | onlyThirdParty (customer : String) (exclusivelyContractedByThisParty : Evidence)
  | unknown | disputed
  deriving Repr

def Principal.isConsumer (p : Principal) (ref : Reference) (src : String) : Guard :=
  match p with
  | .consumer tied => fact src "Der Verbraucher ist Auftraggeber des konkreten Vermittlungsvertrages" tied
  | .onlyThirdParty party tied =>
    if !party.isEmpty && party != ref.loan.borrower && party != ref.broker && tied == .yes then
      fact src "Der Verbraucher ist Vertragspartei des Darlehensvermittlers" .no
    else fact src "Ausschließlich andere Auftraggeber sind für den Vermittlungsvertrag bezeichnet"
      (if tied == .disputed then .disputed else .unknown)
  | .unknown => gap src "Auftraggeber des Darlehensvermittlungsvertrages"
  | .disputed => fact src "Auftraggeber des Darlehensvermittlungsvertrages ist streitig" .disputed

inductive FounderReading where
  | includesRestrictionsInSection513
  | activityOnly (documentedComparison : Evidence)
  deriving Repr

inductive PersonalScope where
  | consumer
  | startUp (account : StartupCreditProtection.StartupCase) (reading : FounderReading)
  | unknown | disputed
  deriving Repr

structure Chronology where
  subjectSince : Moment
  subjectSinceLegallyAssigned : Evidence := .unknown
  asOf : Moment
  brokerageConcluded : Event
  mediationBegan : Event
  futureOrCurrentFinancing : Event
  deriving Repr

def Chronology.inRevision (s : Chronology) : Guard :=
  let src := transactionSource
  .all [
    fact src "Maßgeblicher Beginn dieses Vermittlungsschuldverhältnisses ist für Art. 229 § 71 EGBGB zugeordnet"
      s.subjectSinceLegallyAssigned,
    .check "Der maßgebliche Vermittlungsbezug liegt bei der Auswertung vor" (s.subjectSince.noLaterThan s.asOf),
    .check "Das konkret untersuchte Vermittlungsverhältnis unterliegt dem Stand ab dem 20. November 2026"
      (ConsumerLoanScope.reformCutoff.noLaterThan s.subjectSince),
    match s.brokerageConcluded.observed.when? with
    | none => .top
    | some formed => .all [
      .check "Beobachteter Abschluss dieses Vermittlungsvertrags liegt ab dem gesetzlichen Stichtag"
        (ConsumerLoanScope.reformCutoff.noLaterThan formed),
      if s.subjectSince.noLaterThan formed then .top
      else fact src "Beginn des Vermittlungsschuldverhältnisses ist später als der belegte Vertragsabschluss" .disputed],
    Event.consistent [s.brokerageConcluded,s.mediationBegan,s.futureOrCurrentFinancing] src]

structure Case where
  ref : Reference
  funding : Funding
  chronology : Chronology
  personallyProtected : PersonalScope
  brokerRole : RoleEvidence := .given .unknown
  method : Method
  undertakenForThisCustomerAndFunding : Evidence := .unknown
  remuneration : RemunerationBasis
  principal : Principal
  deriving Repr

def Case.base (c : Case) : Guard := .all [
  c.chronology.inRevision,
  .check "Konkret bezeichnetes Geschäft verbindet diesen Vermittler, Darlehensnehmer und rechtlich anderen Darlehensgeber"
    (!c.ref.id.isEmpty && !c.ref.broker.isEmpty && c.ref.broker != c.ref.loan.borrower &&
      c.ref.broker != c.ref.loan.lender && c.ref.loan == c.funding.context.reference &&
      sameMoment c.funding.context.asOf c.chronology.asOf),
  match c.chronology.subjectSince.tick?,c.chronology.asOf.tick? with
  | some atTime,some asOf => c.brokerRole.guard c.ref.broker c.ref.id atTime asOf false
  | _,_ => gap transactionSource "Unternehmerrolle des konkret geprüften Vermittlers",
  c.method.included,
  fact c.method.source "Aufgabe wurde genau für diese Person und die bezeichnete Finanzierung vertraglich übernommen"
    c.undertakenForThisCustomerAndFunding,
  c.remuneration.paidService c.ref]

def Case.founderQualifies (c : Case) (a : StartupCreditProtection.StartupCase) (r : FounderReading) : Guard :=
  if c.ref.loan != a.context.reference || !sameMoment c.funding.context.atTime a.context.atTime then
    gap founderSource "Prüfung der Gründung betrifft die bezeichnete Finanzierung und ihren Zeitbezug"
  else .all [
    a.purpose.applies a.context,
    .check "Bezugspunkt ist eine Aufnahmefinanzierung, die vermittelt werden kann"
      (match a.transaction with | .instalmentDelivery _ => false | _ => true),
    match r with
    | .includesRestrictionsInSection513 => .all [.deny a.exceeds,.deny a.crowdfundingApplies]
    | .activityOnly adopted =>
      .all [fact founderSource "Für den Vergleich wurde eine auf die Gründungstätigkeit beschränkte Lesart ausdrücklich gewählt" adopted,
        .assumed "Künstliches Vergleichsprofil behandelt Betrags- und EU-Ausnahme nur als Einschränkung der §§ 491 bis 512" true [founderSource]]]

def Case.protectedFunding (c : Case) (test : Funding → Guard) : Guard :=
  match c.personallyProtected with
  | .consumer => test c.funding
  | .startUp a reading => .all [c.founderQualifies a reading,test c.funding.inConsumerRole]
  | .unknown => gap transactionSource "Verbraucherstellung oder nachgewiesene gleichgestellte Existenzgründung"
  | .disputed => fact transactionSource "Verbraucherstellung oder Gleichstellung des Auftraggebers ist streitig" .disputed

def Case.general (c : Case) : Guard := .all [c.base,c.protectedFunding fun f =>
  .all [f.general,.deny f.specialAidException]]

def Case.immovable (c : Case) : Guard := .all [c.base,c.protectedFunding fun f =>
  .all [f.immovable,.deny f.specialAidException]]

def Case.applies (c : Case) : Guard := .any [c.general,c.immovable]

def Case.exception (c : Case) : Guard :=
  .all [c.base,c.protectedFunding Funding.specialAidException]

def Case.consumerContract (c : Case) (source : String) : Guard :=
  .all [c.applies,c.principal.isConsumer c.ref source]

def Case.withEstablishedFinancingConclusion (c : Case) (source : String) (test : Event → Guard) : Guard :=
  let underlying := c.funding.context
  let conclusion := c.chronology.futureOrCurrentFinancing
  if !underlying.formed.established then gap source "Tatsächlicher Abschluss der bezeichneten Finanzierung bleibt offen"
  else
    let assigned := match conclusion.observed with
      | .occurred when =>
        if sameMoment when underlying.atTime then .top
        else fact source "Vermittlungs- und Finanzierungsakte belegen verschiedene Abschlusszeiten derselben Finanzierung" .disputed
      | .absent => fact source "Ausbleiben und bereits geschlossener Vertrag sind für dieselbe Finanzierung festgestellt" .disputed
      | .disputed => fact source "Tatsächlicher Abschluss der bezeichneten Finanzierung ist streitig" .disputed
      | .unknown => .top
    if !assigned.established then assigned
    else .all [underlying.formed,assigned,
      test ⟨if conclusion.name.isEmpty then c.ref.loan.loan ++ " · Abschluss" else conclusion.name,
        .occurred underlying.atTime⟩]

end GermanLegalLean.BGB.LoanBrokerageScope
