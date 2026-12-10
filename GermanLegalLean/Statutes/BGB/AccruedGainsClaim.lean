import GermanLegalLean.Statutes.BGB.AccruedGainsAccounting
import GermanLegalLean.Statutes.BGB.AccruedGainsAtTermination
import GermanLegalLean.Statutes.BGB.Form

namespace GermanLegalLean.BGB.AccruedGainsClaim

open FamilySupport AccruedGainsValuation AccruedGainsAccounting AccruedGainsAtTermination
open MarriageImpediments (Key)
open KinshipAndParentage (Event)
open Std.Internal (Rat mkRat)

abbrev halfSurplusSource := "bgb.1378.1.1.half-of-excess-payable-to-other-spouse"
abbrev assetsCeilingSource := "bgb.1378.2.1.ceiling-by-available-net-assets-of-debtor"
abbrev renewedCeilingSource := "bgb.1378.2.2.ceiling-increased-by-added-losses"
abbrev arisesSource := "bgb.1378.3.1.claim-arises-when-matrimonial-regime-ends"
abbrev inheritableSource := "bgb.1378.3.1.claim-inheritable-from-termination"
abbrev transferableSource := "bgb.1378.3.1.claim-transferable-from-termination"
abbrev agreementFormSource := "bgb.1378.3.2.divorce-settlement-requires-notarial-form"
abbrev protocolSource := "bgb.1378.3.2.apply-127a-to-judicial-settlement"
abbrev advanceSource := "bgb.1378.3.3.no-other-obligation-to-dispose-of-claim-before-termination"

inductive Route where
  | terminationWhileBothLiving (grounds : OtherTermination)
  | deathOfDebtor (context : DeathContext) (grounds : NoInheritanceAndNoLegacy)
  deriving Repr

def Route.applies (r : Route) (debtor creditor : Schedule) : Guard :=
  match r with
  | .terminationWhileBothLiving ended => .all [
    ended.equalization debtor.regime,
    .check "Das zugeordnete Ereignis beendet gerade den Güterstand der vorliegenden Vermögensrechnungen"
      (ended.endOfRegime.docket == debtor.termination.docket &&
        ended.endOfRegime.ended.time == debtor.termination.ended.time)]
  | .deathOfDebtor d f => .all [
    f.monetaryRoute d,
    .check "Die Forderung wird für den Überlebenden gegen den Nachlass des anderen Ehegatten desselben Güterstands geprüft"
      (d.regime.marriage.marriage == debtor.scope.marriage &&
        d.endOfRegime.docket == debtor.termination.docket &&
        d.endOfRegime.ended.time == debtor.termination.ended.time &&
        d.estate.asOf == debtor.regime.marriage.asOf &&
        debtor.scope.person == d.deceased && creditor.scope.person == d.survivor)]

inductive CeilingProfile where
  | clearCasesOnly
  | nonnegativeBase (applicationToThisLossConfirmed : Evidence)
  | signedAddition (applicationToThisLossConfirmed : Evidence)
  deriving Repr

structure ClaimReview where
  id : String
  debtor : GainFile
  creditor : GainFile
  route : Route
  ceilingProfile : CeilingProfile := .clearCasesOnly
  deriving Repr

def ClaimReview.bound (c : ClaimReview) (source : String) : Guard :=
  let payer := c.debtor.schedule
  let other := c.creditor.schedule
  .all [payer.finish source,other.finish source,
    .check "Rechnungspaar bezeichnet die beiden Ehegatten im selben Güterstand für die gleiche Zeit und Vergleichseinheit"
      (!c.id.isEmpty && payer.scope.marriage == other.scope.marriage && payer.scope.person != other.scope.person &&
        payer.scope.comparisonUnit == other.scope.comparisonUnit && payer.entryAt == other.entryAt &&
        payer.termination.docket == other.termination.docket &&
        payer.termination.ended.time == other.termination.ended.time && payer.closingAt == other.closingAt &&
        payer.regime.marriage.asOf == other.regime.marriage.asOf),
    c.route.applies payer other]

def ClaimReview.basis (c : ClaimReview) : Guard := .all [
  c.bound halfSurplusSource,
  match c.debtor.gain,c.creditor.gain with
  | some payer,some other => .check s!"Zugewinn des vorgesehenen Schuldners ({payer}) übersteigt den des anderen Ehegatten ({other})"
      (other < payer)
  | _,_ => gap halfSurplusSource "Zugewinnbeträge beider Ehegatten sind vollständig ermittelt"]

def ClaimReview.nominal (c : ClaimReview) : Option Rat := do
  if !(c.basis.established) then none else
    let debtor ← c.debtor.gain
    let creditor ← c.creditor.gain
    return mkRat (Int.ofNat (debtor - creditor)) 2

def ClaimReview.availableNet (c : ClaimReview) : Option Int :=
  if (c.bound assetsCeilingSource).established then c.debtor.checkedClosing.total c.debtor.schedule .closing
  else none

def ClaimReview.addedBack (c : ClaimReview) : Option Nat := do
  if (c.debtor.closingContributions.established) then
    return (← c.debtor.loss.mapM (·.contribution c.debtor.schedule)).sum
  else none

def ClaimReview.ceiling (c : ClaimReview) : Option Nat := do
  let net ← c.availableNet
  let extra ← c.addedBack
  if 0 ≤ net || extra == 0 then return net.toNat + extra
  else
    match c.ceilingProfile with
    | .nonnegativeBase .yes => some (net.toNat + extra)
    | .signedAddition .yes => some ((net + Int.ofNat extra).toNat)
    | _ => none

def ClaimReview.ceilingBasis (c : ClaimReview) : Guard :=
  let source := renewedCeilingSource
  match c.availableNet,c.addedBack with
  | some net,some extra =>
    if 0 ≤ net || extra == 0 then .top else
      match c.ceilingProfile with
      | .clearCasesOnly => gap source "Bei Überschuldung mit Hinzurechnung ist die rechtliche Behandlung der Höchstgrenze geklärt"
      | .nonnegativeBase e => .all [
        .assumed "Im gewählten Rechenprofil ist die Ausgangsgrenze vor der fiktiven Hinzurechnung mindestens null." true [source],
        fact source "Dieses Rechenprofil ist für die konkrete Vergleichsrechnung gewählt" e]
      | .signedAddition e => .all [
        .assumed "Im gewählten Rechenprofil wird die Hinzurechnung zunächst zum signierten Nettovermögen addiert." true [source],
        fact source "Dieses Rechenprofil ist für die konkrete Vergleichsrechnung gewählt" e]
  | _,_ => gap source "Tatsächlicher Nettobestand und festgestellte Hinzurechnung sind ermittelt"

def ClaimReview.payable (c : ClaimReview) : Option Rat := do
  let claimed ← c.nominal
  let cap ← c.ceiling
  let maximum := mkRat (Int.ofNat cap) 1
  return if claimed ≤ maximum then claimed else maximum

def ClaimReview.payableGuard (c : ClaimReview) : Guard := .all [
  c.basis,c.ceilingBasis,
  match c.payable with
  | some amount => .check "Es verbleibt eine positive Forderung nach Anwendung der gesetzlichen Begrenzung" (0 < amount)
  | none => gap assetsCeilingSource "Ausgleichsforderung und maßgebliche Begrenzung sind aus den zugeordneten Bilanzen bestimmt"]

def ClaimReview.subject (c : ClaimReview) : String :=
  c.id ++ " / " ++ c.creditor.schedule.scope.person ++ " gegen " ++ c.debtor.schedule.scope.person

def ClaimReview.rules (c : ClaimReview) : List (Branch String) :=
  let relevantTime := c.debtor.schedule.closingAt
  let endTime := c.debtor.schedule.termination.ended.time
  let payable := c.payableGuard
  let quantified := fun label (amount : Option Rat) => match amount with
    | some val => s!"{label} beträgt {val} {c.debtor.schedule.scope.comparisonUnit}."
    | none => s!"Der Betrag für {label} bleibt im geprüften Fall offen."
  let ceiling := c.ceiling.map (fun n => mkRat (Int.ofNat n) 1)
  [emit "haelfte-des-zugewinnueberschusses" c.subject (quantified "Die Hälfte des Zugewinnüberschusses vor Begrenzung" c.nominal)
    [halfSurplusSource] c.basis relevantTime,
   emit "ausgleich-forderung-wertgrenze" c.subject (quantified "Die Obergrenze nach Berücksichtigung gesetzlicher Hinzurechnungen" ceiling)
    [assetsCeilingSource] (.all [c.bound assetsCeilingSource,c.ceilingBasis,
      if ceiling.isSome then .top else gap assetsCeilingSource "Die Obergrenze ist rechnerisch und ihrem rechtlichen Ansatz nach geklärt"])
    relevantTime,
   emit "obergrenze-durch-hinzurechnung-erhoeht" c.subject
    "Berücksichtigte Vermögensminderungen erhöhen die für die Ausgleichsforderung maßgebliche Obergrenze."
    [renewedCeilingSource] (.all [c.bound renewedCeilingSource,
      match c.addedBack with
      | some extra => .check "Dem Endvermögen wird aufgrund von § 1375 Absatz 2 Satz 1 ein positiver Betrag hinzugerechnet" (0 < extra)
      | none => gap renewedCeilingSource "Die für die Obergrenze maßgeblichen Hinzurechnungen sind ermittelt"]) relevantTime,
   emit "entstehung-der-ausgleichsforderung" c.subject (quantified "Die bei Beendigung des Güterstands entstandene Ausgleichsforderung" c.payable)
    [halfSurplusSource,assetsCeilingSource,arisesSource] payable endTime,
   emit "ausgleichsforderung-vererblich" c.subject
    "Seit der Beendigung dieses Güterstands ist die entstandene Ausgleichsforderung vererblich."
    [inheritableSource] payable endTime,
   emit "ausgleichsforderung-uebertragbar" c.subject
    "Seit der Beendigung dieses Güterstands ist die entstandene Ausgleichsforderung übertragbar."
    [transferableSource] payable endTime]

inductive AgreementRecord where
  | notarized (agreement : String) (underApplicableNotarialLaw : Evidence)
  | judicialSettlement (agreement proceeding : String) (inCourtProtocol underCivilProcedure : Evidence)
  | noRequiredForm (confirmed : Evidence)
  | unknown | disputed
  deriving Repr

structure DissolutionAgreement where
  marriage : Key
  id : String
  pendingProceeding : String
  agreementAt : Event
  proceedingPendingFrom : Event
  endingTheMarriageIsProceedingObject : Evidence := .unknown
  proceedingStillPendingForAgreement : Evidence := .unknown
  agreementAddressesGainsOnDissolution : Evidence := .unknown
  record : AgreementRecord := .unknown
  deriving Repr

def DissolutionAgreement.applies (a : DissolutionAgreement) (s : Schedule) : Guard := .all [
  s.start agreementFormSource,
  .check "Vereinbarung und Auflösungsverfahren sind derselben Ehe ausdrücklich zugeordnet"
    (a.marriage == s.scope.marriage && !a.id.isEmpty && !a.pendingProceeding.isEmpty),
  a.agreementAt.byCutoff agreementFormSource "Die Ehegatten trafen die konkret bezeichnete Vereinbarung" s.regime.marriage.asOf,
  a.proceedingPendingFrom.byCutoff agreementFormSource "Das Auflösungsverfahren ist zu einem bestimmten Zeitpunkt anhängig geworden"
    s.regime.marriage.asOf,
  (match a.proceedingPendingFrom.time,a.agreementAt.time with
  | some prior,some atTime => .check "Das Auflösungsverfahren betrifft eine bereits geschlossene Ehe und lief bei der Vereinbarung"
      (s.regime.marriedAt ≤ prior && prior ≤ atTime)
  | _,_ => gap agreementFormSource "Verfahrensbeginn und Vereinbarung sind zeitlich zugeordnet"),
  fact agreementFormSource "Das konkrete Verfahren ist auf Auflösung der Ehe gerichtet" a.endingTheMarriageIsProceedingObject,
  fact agreementFormSource "Das Verfahren war beim Treffen dieser Vereinbarung tatsächlich noch anhängig"
    a.proceedingStillPendingForAgreement,
  fact agreementFormSource "Die Vereinbarung regelt den Zugewinnausgleich für den Fall der Eheauflösung"
    a.agreementAddressesGainsOnDissolution]

def DissolutionAgreement.protocol (a : DissolutionAgreement) : Guard :=
  match a.record with
  | .judicialSettlement id proceeding exact procedural => .all [
    .check "Der gerichtliche Vergleich mit Protokoll betrifft genau diese Vereinbarung im betreffenden Verfahren"
      (id == a.id && proceeding == a.pendingProceeding),
    fact protocolSource "Die konkret auf die Vereinbarung bezogenen Erklärungen wurden im Verfahren in Ehesachen vor dem Prozessgericht zu Protokoll genommen" exact,
    Form.courtSettlementSubstitution {
      judicialSettlement := .yes
      declarationsInProtocol := exact
      protocolMeetsZPO := procedural }]
  | .unknown => gap protocolSource "Protokollierung der konkreten Vereinbarung nach § 127a ist geprüft"
  | .disputed => fact protocolSource "Protokollierung ist streitig" .disputed
  | _ => .bottom

def DissolutionAgreement.form (a : DissolutionAgreement) : Guard :=
  match a.record with
  | .notarized id valid =>
    if id == a.id then
      fact agreementFormSource "Die Vereinbarung ist nach den einschlägigen Regeln notariell beurkundet" valid
    else gap agreementFormSource "Eine notarielle Urkunde zu dieser Vereinbarung ist festgestellt"
  | .judicialSettlement id proceeding .. =>
    if id == a.id && proceeding == a.pendingProceeding then a.protocol
    else gap agreementFormSource "Die Beurkundungsform ist für diese Vereinbarung im konkreten Verfahren festgestellt"
  | .noRequiredForm .yes => fact agreementFormSource "Eine gesetzlich anerkannte Beurkundungsform liegt vor" .no
  | .noRequiredForm .disputed | .disputed => fact agreementFormSource "Erfüllung des gesetzlichen Beurkundungserfordernisses ist streitig" .disputed
  | .noRequiredForm _ | .unknown => gap agreementFormSource "Eine gesetzlich anerkannte Beurkundungsform ist für diese Vereinbarung nachgewiesen"

def DissolutionAgreement.rules (a : DissolutionAgreement) (s : Schedule) : List (Branch String) :=
  let scope := a.applies s
  [emit "aufloesungsvereinbarung-notariell-zu-beurkunden" a.id
    "Die im laufenden Auflösungsverfahren für den Auflösungsfall getroffene Zugewinnausgleichsvereinbarung unterliegt dem gesetzlichen Beurkundungserfordernis."
    [agreementFormSource] scope a.agreementAt.time,
   emit "aufloesungsvereinbarung-form-erfuellt" a.id
    "Das gesetzliche Beurkundungserfordernis ist für diese Vereinbarung erfüllt."
    [agreementFormSource] (.all [scope,a.form]) a.agreementAt.time,
   emit "gerichtliches-protokoll-ersetzt-beurkundung" a.id
    "Die konkrete Protokollierung des gerichtlichen Vergleichs im Verfahren in Ehesachen ersetzt nach § 127a die notarielle Beurkundung."
    [protocolSource] (.all [scope,a.protocol]) a.agreementAt.time]

structure AdvanceDisposition where
  marriage : Key
  attemptingSpouse : String
  instrument : String
  attemptedAt : Event
  undertakingToDisposeOfEqualizationClaim : Evidence := .unknown
  reservedDissolutionAgreement : Option DissolutionAgreement := none
  expresslyNoQualifyingDissolutionAgreement : Evidence := .unknown
  deriving Repr

def AdvanceDisposition.precedesTermination (a : AdvanceDisposition) (s : Schedule) : Guard :=
  let unknownTiming := gap advanceSource "Der rechtliche Güterstand bestand beim Versuch der Verpflichtung fort"
  match a.attemptedAt.time with
  | none => unknownTiming
  | some atTime =>
    match s.termination.ended.time with
    | some endedAt =>
      if s.termination.ended.occurred == .yes && s.termination.endsThisCommunityOfAccruedGains == .yes &&
          s.termination.marriage == s.scope.marriage then
        .check "Die versuchte Verpflichtung liegt vor der tatsächlichen Beendigung des Güterstands"
          (s.entryAt ≤ atTime && atTime < endedAt)
      else if atTime == s.regime.regimeReviewAt then .top else unknownTiming
    | none => if atTime == s.regime.regimeReviewAt then .top else unknownTiming

def AdvanceDisposition.prohibited (a : AdvanceDisposition) (s : Schedule) : Guard := .all [
  s.start advanceSource,
  .check "Die vorzeitige Verpflichtung betrifft den Ehegatten in diesem Güterstand und eine konkret bezeichnete Erklärung"
    (a.marriage == s.scope.marriage && a.attemptingSpouse == s.scope.person && !a.instrument.isEmpty),
  a.attemptedAt.byCutoff advanceSource "Der bezeichnete Ehegatte hat die Verpflichtung im Prüfzeitraum versucht"
    s.regime.marriage.asOf,
  a.precedesTermination s,
  fact advanceSource "Der Ehegatte wollte sich zur Verfügung über die konkrete Ausgleichsforderung verpflichten"
    a.undertakingToDisposeOfEqualizationClaim,
  match a.reservedDissolutionAgreement with
  | none => fact advanceSource "Ein Fall der für die Eheauflösung gesetzlich vorgesehenen Vereinbarung ist geprüft und ausgeschlossen"
      a.expresslyNoQualifyingDissolutionAgreement
  | some agreement =>
    if agreement.marriage != a.marriage || agreement.id != a.instrument ||
        agreement.agreementAt.time != a.attemptedAt.time then
      gap advanceSource "Die als Ausnahme geltend gemachte Vereinbarung ist genau dieser Erklärung zugerechnet"
    else .deny (agreement.applies s)]

def AdvanceDisposition.rule (a : AdvanceDisposition) (s : Schedule) : Branch String :=
  emit "verpflichtung-ueber-kuenftige-ausgleichsforderung-gesperrt" a.instrument
    "Vor der Beendigung des Güterstands ist die versuchte Verpflichtung zur Verfügung über die Ausgleichsforderung in diesem Umfang ausgeschlossen."
    [advanceSource] (a.prohibited s) a.attemptedAt.time

end GermanLegalLean.BGB.AccruedGainsClaim
