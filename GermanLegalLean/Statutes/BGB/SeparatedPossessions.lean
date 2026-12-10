import GermanLegalLean.Statutes.BGB.FamilySupport

namespace GermanLegalLean.BGB.SeparatedPossessions

open FamilySupport
open MarriageImpediments (Key)

abbrev ownReturnSource := "bgb.1361a.1.1.claim-own-household-item"
abbrev allowUseSource := "bgb.1361a.1.2.leave-item-for-the-other-spouses-separated-household"
abbrev distributionSource := "bgb.1361a.2.1.equitable-distribution-of-joint-household-items"
abbrev courtSource := "bgb.1361a.3.1.competent-court-decides-if-no-agreement"
abbrev usePaymentSource := "bgb.1361a.3.2.court-may-set-appropriate-usage-payment"
abbrev unchangedTitleSource := "bgb.1361a.4.1.title-unaffected"
abbrev otherTitleAgreementSource := "bgb.1361a.4.1.different-ownership-agreement-excepts-title-rule"
abbrev debtorPresumptionSource := "bgb.1362.1.1.creditor-presumption-of-ownership-by-debtor"
abbrev separatedPossessionSource := "bgb.1362.1.2.presumption-excluded-while-apart-for-nondebtors-possession"
abbrev bearerSource := "bgb.1362.1.3.bearer-instrument-like-movable"
abbrev blankIndorsedSource := "bgb.1362.1.3.blank-indorsed-order-instrument-like-movable"
abbrev personalSpousesSource := "bgb.1362.2.1.ownership-presumption-for-personal-use-between-spouses"
abbrev personalCreditorSource := "bgb.1362.2.1.ownership-presumption-for-personal-use-with-creditors"

inductive AllocationTitle where
  | sole (owner : String) | jointSpouses | outside | unknown | disputed
  deriving Repr

structure HouseholdObject where
  marriage : Key
  id : String
  atTime : Tick
  householdObjectForTheseSpouses : Evidence := .unknown
  title : AllocationTitle := .unknown
  deriving Repr

def HouseholdObject.separationScope (f : HouseholdObject) (c : Couple) (source : String) : Guard := .all [
  c.bound source,
  .check "Haushaltsgegenstand, Ehe und Stichtag sind bestimmt"
    (f.marriage == c.marriage && f.atTime == c.atTime && !f.id.isEmpty),
  fact source "Die Ehegatten leben im beurteilten Zeitpunkt getrennt" c.liveApart,
  fact source "Die bezeichnete Sache ist als Haushaltsgegenstand dieser Ehegatten eingeordnet"
    f.householdObjectForTheseSpouses]

def AllocationTitle.belongsTo (a : AllocationTitle) (person source : String) : Guard :=
  match a with
  | .sole owner => .check "Dieser Ehegatte ist Alleineigentümer des bezeichneten Haushaltsgegenstands" (owner == person)
  | .jointSpouses | .outside => .bottom
  | .unknown => gap source "Das Eigentum am konkret geltend gemachten Haushaltsgegenstand ist geprüft"
  | .disputed => fact source "Eigentum ist streitig" .disputed

def AllocationTitle.both (a : AllocationTitle) (source : String) : Guard :=
  match a with
  | .jointSpouses => .top
  | .sole _ | .outside => .bottom
  | .unknown => gap source "Gemeinsames Eigentum der Ehegatten ist geprüft"
  | .disputed => fact source "Gemeinsames Eigentum der Ehegatten ist streitig" .disputed

structure ReturnReview where
  object : HouseholdObject
  owner : String
  otherSpouse : String
  request : String
  extent : String
  otherSpousePossessesItem : Evidence := .unknown
  itemNeededInOtherSpousesSeparateHousehold : Evidence := .unknown
  equitableToAllowUseInThisExtent : Evidence := .unknown
  deriving Repr

def ReturnReview.ownershipBasis (f : ReturnReview) (c : Couple) (source : String) : Guard := .all [
  f.object.separationScope c source,c.between f.owner f.otherSpouse source,
  .check "Das konkrete Begehren und sein Umfang sind bezeichnet" (!f.request.isEmpty && !f.extent.isEmpty),
  f.object.title.belongsTo f.owner source]

def ReturnReview.returnBasis (f : ReturnReview) (c : Couple) : Guard := .all [
  f.ownershipBasis c ownReturnSource,
  fact ownReturnSource "Der andere Ehegatte hat den herausverlangten Gegenstand im Besitz" f.otherSpousePossessesItem]

def ReturnReview.useOwed (f : ReturnReview) (c : Couple) : Guard := .all [
  f.ownershipBasis c allowUseSource,
  fact allowUseSource "Der andere Ehegatte benötigt die Sache für seinen abgesonderten Haushalt im geprüften Umfang"
    f.itemNeededInOtherSpousesSeparateHousehold,
  fact allowUseSource "Die Gebrauchsüberlassung entspricht im geprüften Umfang den Umständen und der Billigkeit"
    f.equitableToAllowUseInThisExtent]

def ReturnReview.mayDemandWithoutUseReservation (f : ReturnReview) (c : Couple) : Guard :=
  .all [f.returnBasis c,.deny (f.useOwed c)]

def ReturnReview.rules (f : ReturnReview) (c : Couple) : List (Branch String) :=
  [emit "owner-has-basis-to-recover-their-household-item" f.request
    "Alleineigentum und Besitzlage tragen das Herausgabeverlangen dem Grunde nach. Die Pflicht zur Gebrauchsüberlassung wird für denselben Umfang eigens geprüft."
    [ownReturnSource] (f.returnBasis c) (some f.object.atTime),
   emit "owner-must-allow-use-for-other-spouses-separate-household" f.request
    "Der Eigentümer muss dem anderen Ehegatten den Gegenstand im ausdrücklich geprüften Umfang zum Gebrauch überlassen."
    [allowUseSource] (f.useOwed c) (some f.object.atTime),
   emit "owner-can-demand-return-free-of-the-use-reservation" f.request
    "Das Herausgabeverlangen ist im geprüften Umfang von der Pflicht zur Gebrauchsüberlassung frei."
    [ownReturnSource,allowUseSource] (f.mayDemandWithoutUseReservation c) (some f.object.atTime)]

structure CommonAllocation where
  object : HouseholdObject
  request : String
  recipient : String
  specifiedUse : String
  allocationEquitableForThisObject : Evidence := .unknown
  deriving Repr

def CommonAllocation.applies (a : CommonAllocation) (c : Couple) : Guard :=
  let source := distributionSource
  .all [a.object.separationScope c source,a.object.title.both source,
    .check "Konkrete Verteilung ist für diesen Gegenstand und einen bestimmten Ehegatten bezeichnet"
      (c.marriage.contains a.recipient && !a.request.isEmpty && !a.specifiedUse.isEmpty),
    fact source "Die konkrete Verteilung entspricht für den gemeinsam gehörenden Gegenstand der Billigkeit"
      a.allocationEquitableForThisObject]

def CommonAllocation.rule (a : CommonAllocation) (c : Couple) : Branch String :=
  emit "equitable-use-allocation-of-jointly-owned-household-item" a.request
    "Der gemeinsam gehörende Haushaltsgegenstand wird so zugeteilt, wie es im konkret geprüften Umfang der Billigkeit entspricht."
    [distributionSource] (a.applies c) (some a.object.atTime)

structure CourtReview where
  object : HouseholdObject
  docket : String
  court : String
  scope : String
  noAgreementInThisHouseholdDispute : Evidence := .unknown
  courtHasJurisdiction : Evidence := .unknown
  deriving Repr

def CourtReview.competent (a : CourtReview) (c : Couple) : Guard :=
  let source := courtSource
  .all [a.object.separationScope c source,
    .check "Gericht, Verfahren und konkreter Streitpunkt der Haushaltsverteilung sind bestimmt"
      (!a.docket.isEmpty && !a.court.isEmpty && !a.scope.isEmpty),
    fact source "Die Ehegatten konnten sich über den konkret bezeichneten Gegenstand und Umfang nicht einigen"
      a.noAgreementInThisHouseholdDispute,
    fact source "Das angegebene Gericht ist für diesen Haushaltsstreit zuständig" a.courtHasJurisdiction]

def CourtReview.rule (a : CourtReview) (c : Couple) : Branch String :=
  emit "court-decides-specific-household-dispute" a.docket
    "Das zuständige Gericht entscheidet über den Haushaltsgegenstand, weil sich die Ehegatten im konkret bezeichneten Umfang nicht einigen konnten."
    [courtSource] (a.competent c) (some a.object.atTime)

structure UseCompensation where
  marriage : Key
  object : String
  docket : String
  payer : String
  recipient : String
  extent : String
  appropriatePaymentForThisUse : Evidence := .unknown
  deriving Repr

def UseCompensation.maySet (f : UseCompensation) (a : CourtReview) (c : Couple) : Guard :=
  let source := usePaymentSource
  .all [a.competent c,c.between f.payer f.recipient source,
    .check "Vergütung ist der Nutzung dieses Gegenstands und demselben Verfahren zugeordnet"
      (f.marriage == a.object.marriage && f.object == a.object.id && f.docket == a.docket && !f.extent.isEmpty),
    fact source "Die konkret beurteilte Nutzungsvergütung entspricht dem Umfang und ist angemessen"
      f.appropriatePaymentForThisUse]

def UseCompensation.rule (f : UseCompensation) (a : CourtReview) (c : Couple) : Branch String :=
  emit "court-can-set-appropriate-household-use-compensation" a.docket
    "Das Gericht kann für die Nutzung des zugeteilten Haushaltsgegenstands im konkret geprüften Umfang eine angemessene Vergütung festsetzen."
    [usePaymentSource] (f.maySet a c) (some a.object.atTime)

structure TitleReview where
  object : HouseholdObject
  useAllocation : String
  allocationOccurred : Evidence := .unknown
  validDifferentAgreementOverTitle : Evidence := .unknown
  deriving Repr

def TitleReview.agreement (a : TitleReview) (c : Couple) : Guard := .all [
  a.object.separationScope c unchangedTitleSource,
  .check "Gebrauchszuordnung und geprüfter Titel betreffen denselben bezeichneten Gegenstand" !a.useAllocation.isEmpty,
  fact unchangedTitleSource "Die Gebrauchsverteilung wurde vorgenommen" a.allocationOccurred]

def TitleReview.rules (a : TitleReview) (c : Couple) : List (Branch String) :=
  let accepted := fact otherTitleAgreementSource
    "Die Ehegatten haben für diesen Gegenstand eine wirksame und inhaltlich abweichende Eigentumsvereinbarung getroffen"
    a.validDifferentAgreementOverTitle
  [emit "household-allocation-leaves-ownership-unaffected" a.object.id
    "Die Gebrauchsverteilung des Haushaltsgegenstands lässt die Eigentumsverhältnisse unberührt."
    [unchangedTitleSource] (.all [a.agreement c,.deny accepted]) (some a.object.atTime),
   emit "title-preservation-yields-to-specific-ownership-agreement" a.object.id
    "Die Eigentumsverhältnisse sind nach der abweichenden wirksamen Vereinbarung der Ehegatten einzuordnen."
    [otherTitleAgreementSource] (.all [a.agreement c,accepted]) (some a.object.atTime)]

inductive ObjectKind where
  | movable | bearerInstrument | orderInstrument (blankIndorsement : Evidence)
  | outside | unknown | disputed
  deriving Repr

def ObjectKind.treatedAsMovable (a : ObjectKind) (source : String) : Guard :=
  match a with
  | .movable | .bearerInstrument => .top
  | .orderInstrument blank => fact blankIndorsedSource "Dieses Orderpapier ist mit einem Blankoindossament versehen" blank
  | .outside => .bottom
  | .unknown => gap source "Die Sache ist rechtlich als beweglich oder gleichgestelltes Papier eingeordnet"
  | .disputed => fact source "Rechtliche Einordnung der Sache ist streitig" .disputed

inductive Possession where
  | singleSpouse (possessor : String)
  | bothSpouses (countedAsPossessionOfOtherSpouseUnderException : Evidence)
  | outside | unknown | disputed
  deriving Repr

def Possession.oneOrBoth (a : Possession) (c : Couple) : Guard :=
  match a with
  | .singleSpouse person => .check "Genau einer dieser Ehegatten besitzt die bezeichnete Sache" (c.marriage.contains person)
  | .bothSpouses _ => .top
  | .outside => .bottom
  | .unknown => gap debtorPresumptionSource "Besitz der Ehegatten an der Sache ist geprüft"
  | .disputed => fact debtorPresumptionSource "Besitz der Sache ist streitig" .disputed

def Possession.nondebtorPossessesForExclusion (a : Possession) (nondebtor : String) : Guard :=
  match a with
  | .singleSpouse person => .check "Der nicht schuldende Ehegatte besitzt die Sache" (person == nondebtor)
  | .bothSpouses counted => fact separatedPossessionSource
      "Die konkrete Form des Mitbesitzes fällt rechtlich unter den Besitz des nicht schuldenden Ehegatten im Ausnahmetatbestand"
      counted
  | .outside => .bottom
  | .unknown => gap separatedPossessionSource "Besitz des nicht schuldenden Ehegatten ist geprüft"
  | .disputed => fact separatedPossessionSource "Besitz des nicht schuldenden Ehegatten ist streitig" .disputed

inductive PersonalUse where
  | exclusively (person : String) (legallyOnlyForPersonalUse : Evidence)
  | sharedOrNotPersonal
  | unknown | disputed
  deriving Repr

def PersonalUse.exclusiveUseBy (a : PersonalUse) (c : Couple) (p source : String) : Guard :=
  match a with
  | .exclusively person legal => .all [
    .check "Die Sache ist gerade diesem Ehegatten zu persönlichem Gebrauch zugeordnet" (p == person && c.marriage.contains p),
    fact source "Die Sache ist ausschließlich zum persönlichen Gebrauch der Person bestimmt" legal]
  | .sharedOrNotPersonal => .bottom
  | .unknown => gap source "Ausschließliche persönliche Zweckbestimmung für einen Ehegatten ist aufgeklärt"
  | .disputed => fact source "Ausschließliche persönliche Zweckbestimmung ist streitig" .disputed

structure PresumptionObject where
  marriage : Key
  id : String
  atTime : Tick
  kind : ObjectKind
  possession : Possession
  personalUse : PersonalUse
  deriving Repr

def PresumptionObject.bound (a : PresumptionObject) (c : Couple) (source : String) : Guard := .all [
  c.bound source,
  .check "Sache, Bezugsehe und Zeitpunkt der Eigentumsvermutung sind bezeichnet"
    (a.marriage == c.marriage && a.atTime == c.atTime && !a.id.isEmpty)]

def PresumptionObject.betweenSpouses (a : PresumptionObject) (c : Couple) (owner : String) : Guard := .all [
  a.bound c personalSpousesSource,a.personalUse.exclusiveUseBy c owner personalSpousesSource]

def PresumptionObject.spousesRule (a : PresumptionObject) (c : Couple) (owner : String) : Branch String :=
  emit "spouses-relative-ownership-presumed-from-exclusive-personal-use" a.id
    s!"Im Verhältnis der Ehegatten zueinander wird das Eigentum von {owner} aufgrund ausschließlicher persönlicher Zweckbestimmung vermutet."
    [personalSpousesSource] (a.betweenSpouses c owner) (some a.atTime)

structure CreditorClaim where
  marriage : Key
  id : String
  object : String
  creditor : String
  debtor : String
  nondebtor : String
  atTime : Tick
  claimAgainstThisSpouse : Evidence := .unknown
  deriving Repr

def CreditorClaim.bound (f : CreditorClaim) (a : PresumptionObject) (c : Couple) (source : String) : Guard := .all [
  a.bound c source,c.between f.debtor f.nondebtor source,
  .check "Gläubiger, Anspruch und Sache sind gerade diesem Schuldner und dem Bewertungszeitpunkt zugeordnet"
    (f.marriage == a.marriage && f.object == a.id && f.atTime == a.atTime && !f.creditor.isEmpty &&
      !c.marriage.contains f.creditor && !f.id.isEmpty),
  fact source "Der konkret prüfende Gläubiger hat die einschlägige Forderung gegen diesen Ehegatten" f.claimAgainstThisSpouse]

def CreditorClaim.debtorBasis (f : CreditorClaim) (a : PresumptionObject) (c : Couple) : Guard :=
  let source := debtorPresumptionSource
  .all [f.bound a c source,a.kind.treatedAsMovable source,a.possession.oneOrBoth c]

def CreditorClaim.separationException (f : CreditorClaim) (a : PresumptionObject) (c : Couple) : Guard := .all [
  f.debtorBasis a c,
  fact separatedPossessionSource "Dieser Gläubiger prüft eine Sache bei rechtlichem Getrenntleben" c.liveApart,
  a.possession.nondebtorPossessesForExclusion f.nondebtor]

def CreditorClaim.personalPresumption (f : CreditorClaim) (a : PresumptionObject) (c : Couple) (p : String) : Guard :=
  .all [f.bound a c personalCreditorSource,a.personalUse.exclusiveUseBy c p personalCreditorSource]

def CreditorClaim.debtorPresumption (f : CreditorClaim) (a : PresumptionObject) (c : Couple) : Guard := .all [
  f.debtorBasis a c,.deny (f.separationException a c),
  .deny (f.personalPresumption a c f.nondebtor)]

def CreditorClaim.concerns (f : CreditorClaim) (a : PresumptionObject) : String :=
  s!"{a.id} · Forderung {f.id} · Gläubiger {f.creditor}"

def CreditorClaim.rules (f : CreditorClaim) (a : PresumptionObject) (c : Couple) : List (Branch String) :=
  let subject := f.concerns a
  let refers := fun p => emit "creditor-relative-ownership-presumed-from-exclusive-personal-use" subject
    s!"Gegenüber diesem Gläubiger wird aufgrund ausschließlicher persönlicher Zweckbestimmung das Eigentum von {p} vermutet."
    [personalCreditorSource] (f.personalPresumption a c p) (some a.atTime)
  let equivalence := match a.kind with
    | .bearerInstrument => [emit "bearer-instrument-treated-like-movable" subject
        "Das Inhaberpapier steht für die beurteilte Eigentumsvermutung einer beweglichen Sache gleich."
        [bearerSource] (f.bound a c bearerSource) (some a.atTime)]
    | .orderInstrument blank => [emit "blank-indorsed-instrument-treated-like-movable" subject
        "Das mit Blankoindossament versehene Orderpapier steht einer beweglichen Sache gleich."
        [blankIndorsedSource] (.all [f.bound a c blankIndorsedSource,
          fact blankIndorsedSource "Das konkrete Orderpapier trägt ein Blankoindossament" blank]) (some a.atTime)]
    | _ => []
  [emit "basis-for-creditor-presumption-of-debtors-ownership" subject
    "Besitz und Art der Sache tragen dem Grunde nach zugunsten dieses Gläubigers die Vermutung, dass der Schuldner Eigentümer der Sache ist."
    [debtorPresumptionSource] (f.debtorBasis a c) (some a.atTime),
   emit "creditor-presumption-for-debtor-after-exceptions" subject
    s!"Im Verhältnis zum Gläubiger wird nach Prüfung der Ausnahmen das Eigentum von {f.debtor} vermutet."
    [debtorPresumptionSource] (f.debtorPresumption a c) (some a.atTime),
   emit "nondebtor-possession-while-apart-displaces-debtor-presumption" subject
    "Die allgemeine Eigentumsvermutung entfällt wegen rechtlichen Getrenntlebens und des hierfür einschlägigen Besitzes des nicht schuldenden Ehegatten."
    [separatedPossessionSource] (f.separationException a c) (some a.atTime),
   emit "nondebtor-personal-use-displaces-incompatible-debtor-presumption" subject
    "Die ausschließliche persönliche Zweckbestimmung für den nicht schuldenden Ehegatten verdrängt die widersprechende allgemeine Vermutung."
    [personalCreditorSource,debtorPresumptionSource]
    (.all [f.debtorBasis a c,f.personalPresumption a c f.nondebtor]) (some a.atTime),
   refers f.debtor,refers f.nondebtor] ++ equivalence

end GermanLegalLean.BGB.SeparatedPossessions
