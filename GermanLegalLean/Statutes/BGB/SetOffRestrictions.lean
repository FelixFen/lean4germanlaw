import GermanLegalLean.Statutes.BGB.SetOff

namespace GermanLegalLean.BGB.SetOffRestrictions

open Obligations (Datum)
open PerformanceBreach (Occurrence Record)

abbrev differentPlacesSource := "bgb.391.1.1.different-places-alone-do-not-bar-setoff"
abbrev placeLossSource := "bgb.391.1.2.compensation-for-loss-caused-by-missing-place-performance"
abbrev appointedPlaceSource := "bgb.391.2.1.presumed-exclusion-for-particular-time-and-place"
abbrev seizureAcquisitionSource := "bgb.392.1.acquisition-after-seizure-of-passive-claim"
abbrev seizureMaturitySource := "bgb.392.1.active-maturity-after-seizure-and-passive-maturity"
abbrev tortSource := "bgb.393.1.passive-claim-from-intentional-tort"
abbrev protectedSource := "bgb.394.1.unattachable-scope-of-passive-claim"
abbrev contributionSource := "bgb.394.2.contribution-exception-for-qualifying-fund-benefits"
abbrev treasurySource := "bgb.395.1.same-treasury-for-listed-public-creditor"

private def premises (sources : List String) (label : String) (v : Evidence) : Guard :=
  .fact label v sources

def evidenceOf (g : Guard) : Evidence :=
  if g.established then .yes else if g.established false then .no
  else if g.gaps.any (fun p => p.evidence == .disputed) then .disputed else .unknown

/-- This marker identifies the complete position or a precisely quantified slice
    for the exact pair and legal time. A protected slice cannot be used to
    decide a differently quantified final discharge. -/
inductive Extent where
  | entire (wholePositionVerified : Evidence)
  | money (active passive : Nat) (unit : String) (boundToBothAmounts : Evidence)
  | unknown | disputed
  deriving BEq, Repr

structure Context where
  claims : SetOff.Claims
  atTime : Tick
  asOf : Tick
  extent : Extent
  pinnedApplies : Evidence := .unknown
  deriving Repr

def Context.scope (c : Context) (sources : List String) : Guard := .all [
  c.claims.reciprocal,
  .check "Bewertung reicht bis zum rechtlich maßgeblichen Zeitpunkt der Aufrechnung" (c.atTime ≤ c.asOf),
  premises sources "Gepinnter Wortlaut ist in diesem Forderungsverhältnis anwendbar" c.pinnedApplies,
  match c.extent with
  | .entire known => premises sources "Befunde betreffen die gesamte geprüfte Aufrechnungslage" known
  | .money active passive unit bound => .all [
      .check "Der abgegrenzte Teilumfang hat zwei positive in derselben Einheit bezeichnete Beträge"
        (active > 0 && passive > 0 && !unit.isEmpty),
      premises sources "Befunde betreffen gerade den abgegrenzten Teil beider Forderungen" bound]
  | .unknown => premises sources "Der genaue Forderungsumfang dieser Prüfung ist offen" .unknown
  | .disputed => premises sources "Der geprüfte Forderungsumfang ist streitig" .disputed]

def Context.matches (c : Context) (claims : SetOff.Claims) (atTime : Tick) : Bool :=
  c.claims == claims && c.atTime == atTime

structure PlaceReview where
  claims : SetOff.Claims
  atTime : Tick
  activeLegalPlace : Datum String
  passiveLegalPlace : Datum String
  distinctDeliveryPlaces : Evidence := .unknown
  deriving Repr

def PlaceReview.differentLegalPerformancePlaces (p : PlaceReview) (c : Context) : Guard :=
  if !c.matches p.claims p.atTime then
    premises [differentPlacesSource, appointedPlaceSource] "Leistungsorte für genau diese beiden Forderungen sind offen" .unknown
  else p.activeLegalPlace.checked "Rechtlich erheblicher Leistungsort der Gegenleistung fehlt" [differentPlacesSource] fun a =>
    p.passiveLegalPlace.checked "Rechtlich erheblicher Leistungsort der Hauptleistung fehlt" [differentPlacesSource] fun b =>
      if a.isEmpty || b.isEmpty then premises [differentPlacesSource] "Die rechtlich erheblichen Leistungsorte sind zu bezeichnen" .unknown
      else .check "Rechtlich bestimmte Leistungsorte der Gegen- und Hauptleistung liegen auseinander" (a != b)

def PlaceReview.different (p : PlaceReview) (c : Context) : Guard :=
  .any [p.differentLegalPerformancePlaces c,
    if !c.matches p.claims p.atTime then
      premises [differentPlacesSource] "Ablieferungsorte für genau diese beiden Forderungen sind offen" .unknown
    else premises [differentPlacesSource] "Die rechtlich beurteilten Ablieferungsorte für genau diese Forderungen sind verschieden"
      p.distinctDeliveryPlaces]

inductive AgreementReading where
  | doubtAboutSetOffAgainstOtherPlace (legalReview : Evidence)
  | expresslyPermitsThisSetOff (legalReview : Evidence)
  | elsewhereAssessed | unknown | disputed
  deriving Repr

structure Appointment where
  claims : SetOff.Claims
  atTime : Tick
  protectsThisPerformance : Evidence := .unknown
  agreedTime : Datum Tick
  agreedPlace : Datum String
  bindingAgreementForBoth : Evidence := .unknown
  reading : AgreementReading := .unknown
  deriving Repr

def Appointment.presumedBan (a : Appointment) (c : Context) (p : PlaceReview) : Guard :=
  if !c.matches a.claims a.atTime then
    premises [appointedPlaceSource] "Eine einschlägige Vereinbarung zu Ort und Zeit für diese Aufrechnung ist offen" .unknown
  else .all [
    premises [appointedPlaceSource] "Die bindende Vereinbarung schützt die maßgebliche Leistung in diesem Forderungspaar"
      a.protectsThisPerformance,
    premises [appointedPlaceSource] "Für die konkret betroffene Leistung sind Zeit und Ort vertraglich fest gebunden"
      a.bindingAgreementForBoth,
    a.agreedTime.checked "Konkrete vereinbarte Leistungszeit fehlt" [appointedPlaceSource] (fun _ => .top),
    a.agreedPlace.checked "Konkreter vereinbarter Leistungsort fehlt" [appointedPlaceSource] fun place =>
      if !c.matches p.claims p.atTime then
        premises [appointedPlaceSource] "Leistungsort der durch die konkret zugeordnete Vereinbarung geschützten Hauptleistung ist offen" .unknown
      else p.passiveLegalPlace.checked "Leistungsort der durch die Vereinbarung geschützten Hauptleistung fehlt" [appointedPlaceSource]
        (fun actual => .check "Vereinbarung bezeichnet den maßgeblichen Leistungsort der geschützten Hauptleistung"
          (!place.isEmpty && place == actual)),
    p.differentLegalPerformancePlaces c,
    match a.reading with
    | .doubtAboutSetOffAgainstOtherPlace known =>
      premises [appointedPlaceSource] "Auslegung lässt gerade die Aufrechnung aus einem anderen Leistungsort zweifelhaft"
        (if known == .no then .unknown else known)
    | .expresslyPermitsThisSetOff known =>
      .deny (premises [appointedPlaceSource] "Die bindende Vereinbarung erlaubt diese Aufrechnung trotz abweichendem Ort"
        (if known == .no then .unknown else known))
    | .elsewhereAssessed | .unknown => premises [appointedPlaceSource] "Vertragsauslegung und Reichweite der Zweifelsregel sind offen" .unknown
    | .disputed => premises [appointedPlaceSource] "Auslegung bezüglich dieser Aufrechnung ist streitig" .disputed]

structure Seizure where
  claims : SetOff.Claims
  id : String
  seized : Occurrence
  legallyEffectiveAgainstThisDebtorAtSetOff : Evidence := .unknown
  acquiringActive : Datum Tick
  maturingActive : Datum Tick
  maturingPassive : Datum Tick
  assessedExtent : Extent := .unknown
  deriving Repr

def Seizure.bound (s : Seizure) (c : Context) (sources : List String) : Guard := .all [
  .check "Beschlagnahmeakte betrifft genau die Hauptforderung der geprüften Aufrechnung"
    (s.claims.passive == c.claims.passive && !s.id.isEmpty),
  s.seized.observed c.atTime "Wirksame Beschlagnahme dieser Hauptforderung" sources,
  premises sources "Die Beschlagnahme ist in diesem konkreten Verhältnis zur Aufrechnungszeit beachtlich"
    s.legallyEffectiveAgainstThisDebtorAtSetOff,
  if s.assessedExtent == c.extent then .top else
    premises sources "Reichweite dieser Beschlagnahme im geprüften Forderungsumfang ist offen" .unknown]

def Seizure.laterAcquisition (s : Seizure) (c : Context) : Guard := .all [
  s.bound c [seizureAcquisitionSource],
  if s.claims.active != c.claims.active then
    premises [seizureAcquisitionSource] "Rechtliches Erwerbsdatum der genau hier geprüften Gegenforderung ist offen" .unknown
  else s.acquiringActive.checked "Rechtlich beurteiltes Erwerbsdatum des Aufrechnenden für die Gegenforderung fehlt" [seizureAcquisitionSource]
    (fun acquisition => .check "Erwerb liegt nach Beschlagnahme und bis zur Aufrechnung" (s.seized.atTime < acquisition && acquisition ≤ c.atTime))]

def Seizure.laterMaturity (s : Seizure) (c : Context) : Guard := .all [
  s.bound c [seizureMaturitySource],
  s.maturingPassive.checked "Fälligkeit gerade der beschlagnahmten Hauptforderung fehlt" [seizureMaturitySource]
    (fun b => .check "Hauptforderung ist vor dem maßgeblichen Aufrechnungszeitpunkt fällig" (b < c.atTime)),
  if s.claims.active != c.claims.active then
    premises [seizureMaturitySource] "Fälligkeit der genau hier geprüften Gegenforderung ist offen" .unknown
  else s.maturingActive.checked "Fälligkeit gerade der Gegenforderung fehlt" [seizureMaturitySource] fun a => .all [
    .check "Gegenforderung wird nach Beschlagnahme bis zum Aufrechnungszeitpunkt fällig" (s.seized.atTime < a && a ≤ c.atTime),
    s.maturingPassive.checked "Fälligkeit gerade der beschlagnahmten Hauptforderung fehlt" [seizureMaturitySource]
      (fun b => .check "Gegenforderung wird später als die beschlagnahmte Hauptforderung fällig" (b < a))]]

structure TortReview where
  claims : SetOff.Claims
  atTime : Tick
  passiveArisesFromTort : Evidence := .unknown
  passiveTortWasIntentional : Evidence := .unknown
  assessedExtent : Extent := .unknown
  deriving Repr

def TortReview.bars (t : TortReview) (c : Context) : Guard :=
  if !c.matches t.claims t.atTime || t.assessedExtent != c.extent then
    premises [tortSource] "Der Rechtsgrund der geprüften Hauptforderung ist offen" .unknown
  else .all [
    premises [tortSource] "Die Hauptforderung stammt gerade aus der bezeichneten unerlaubten Handlung"
      t.passiveArisesFromTort,
    premises [tortSource] "Die diese Hauptforderung begründende unerlaubte Handlung wurde vorsätzlich begangen"
      t.passiveTortWasIntentional]

inductive FundKind where
  | sickness | assistance | death | miners | minersAssociation | noneOfThese | unknown | disputed
  deriving Repr

def FundKind.qualifies : FundKind → Evidence
  | .sickness | .assistance | .death | .miners | .minersAssociation => .yes
  | .noneOfThese => .no | .unknown => .unknown | .disputed => .disputed

structure AttachmentReview where
  claims : SetOff.Claims
  atTime : Tick
  passiveUnattachableInAssessedScope : Evidence := .unknown
  fundKind : FundKind := .unknown
  passiveIsBenefitFromThatFund : Evidence := .unknown
  activeIsRelatedContributionOwed : Evidence := .unknown
  assessedExtent : Extent := .unknown
  deriving Repr

def AttachmentReview.unattachable (a : AttachmentReview) (c : Context) : Guard :=
  if !c.matches a.claims a.atTime || a.assessedExtent != c.extent then
    premises [protectedSource] "Rechtliche Pfändbarkeit der Hauptforderung im konkret geprüften Umfang ist offen" .unknown
  else premises [protectedSource] "Gerade der geprüfte Umfang der Hauptforderung ist der Pfändung rechtlich entzogen"
    a.passiveUnattachableInAssessedScope

def AttachmentReview.exception (a : AttachmentReview) (c : Context) : Guard :=
  if !c.matches a.claims a.atTime || a.assessedExtent != c.extent then
    premises [contributionSource] "Der zugeordnete Kassenbezug oder Beitragsgrund ist offen" .unknown
  else .all [
    premises [contributionSource] "Konkret benannte Kasse gehört zur gesetzlichen Kassenkategorie" a.fundKind.qualifies,
    premises [contributionSource] "Die geprüfte Hauptforderung ist eine aus der einschlägigen Kasse zu beziehende Hebung"
      a.passiveIsBenefitFromThatFund,
    premises [contributionSource] "Die konkret entgegengesetzte Gegenforderung besteht aus geschuldeten, rechtlich zugeordneten Beiträgen"
      a.activeIsRelatedContributionOwed]

inductive PublicCreditor where
  | federation | state | municipality | municipalAssociation | other | unknown | disputed
  deriving Repr

def PublicCreditor.enumerated : PublicCreditor → Evidence
  | .federation | .state | .municipality | .municipalAssociation => .yes
  | .other => .no | .unknown => .unknown | .disputed => .disputed

structure TreasuryReview where
  claims : SetOff.Claims
  atTime : Tick
  passiveCreditorCategory : PublicCreditor
  receivesMainPayment : Datum String
  paysActiveClaim : Datum String
  deriving Repr

def TreasuryReview.applicable (r : TreasuryReview) (c : Context) : Guard :=
  if !c.matches r.claims r.atTime then
    premises [treasurySource] "Rechtsträger der Hauptforderung in diesem Zeitpunkt ist offen" .unknown
  else premises [treasurySource] "Der passive Gläubiger ist Bund, Land, Gemeinde oder anderer Kommunalverband"
    r.passiveCreditorCategory.enumerated

def TreasuryReview.sameTreasury (r : TreasuryReview) (c : Context) : Guard :=
  if !c.matches r.claims r.atTime then
    premises [treasurySource] "Die Kassen für genau dieses Forderungspaar im geprüften Zeitpunkt sind offen" .unknown
  else r.receivesMainPayment.checked "Die rechtlich zuständige Empfangskasse für die Hauptforderung fehlt" [treasurySource] fun inOffice =>
    r.paysActiveClaim.checked "Die für die Begleichung der Gegenforderung zuständige Kasse fehlt" [treasurySource] fun outOffice =>
      if inOffice.isEmpty || outOffice.isEmpty then premises [treasurySource] "Rechtlich zuständige Kassen sind eindeutig zu bezeichnen" .unknown
      else .check "Leistung und Berichtigung sind rechtlich derselben Kasse zugewiesen" (inOffice == outOffice)

structure Review where
  context : Context
  places : PlaceReview
  appointment : Record Appointment := {}
  seizure : Record Seizure := {}
  tort : TortReview
  attachment : AttachmentReview
  treasury : TreasuryReview
  otherRestrictionsCleared : Evidence := .unknown
  deriving Repr

def Review.appointedPlaceBars (r : Review) : Guard :=
  r.appointment.guard "Die konkrete Aufrechnung ist nach der Orts- und Zeitvereinbarung im Zweifel ausgeschlossen"
    [appointedPlaceSource] (fun a => a.presumedBan r.context r.places)

def Review.lateAcquisitionBars (r : Review) : Guard :=
  r.seizure.guard "Rechtlich beachtliche Beschlagnahme mit anschließendem Erwerb der Gegenforderung"
    [seizureAcquisitionSource] (fun s => s.laterAcquisition r.context)

def Review.lateMaturityBars (r : Review) : Guard :=
  r.seizure.guard "Rechtlich beachtliche Beschlagnahme mit nachfolgender und späterer Gegenforderungsfälligkeit"
    [seizureMaturitySource] (fun s => s.laterMaturity r.context)

def Review.attachabilityBars (r : Review) : Guard := .all [
  r.attachment.unattachable r.context, .deny (r.attachment.exception r.context)]

def Review.treasuryBars (r : Review) : Guard := .all [
  r.treasury.applicable r.context, .deny (r.treasury.sameTreasury r.context)]

def Review.bars (r : Review) : Guard := .any [
  r.appointedPlaceBars, r.lateAcquisitionBars, r.lateMaturityBars, r.tort.bars r.context,
  r.attachabilityBars, r.treasuryBars]

def Review.clearance (r : Review) : Guard := .all [
  r.context.scope [differentPlacesSource, seizureAcquisitionSource, seizureMaturitySource, tortSource, protectedSource, treasurySource],
  .deny r.bars,
  premises [] "Sonstige, außerhalb der §§ 391–395 gesondert rechtlich geprüfte Aufrechnungssperren greifen nicht"
    r.otherRestrictionsCleared]

def Review.matchesExtent (r : Review) (f : SetOff.Facts) : Guard :=
  match r.context.extent, f.amounts with
  | .entire known, _ => premises [] "Übergabe deckt den vollständigen Umfang der geprüften Aufrechnungslage" known
  | .money active passive unit bound, some a => .all [
      a.atPosition f.current,
      .check "Übergabe betrifft dieselben geprüften Vergleichsbeträge und dieselbe Einheit"
        (a.active.value? == some active && a.passive.value? == some passive && a.unit == unit),
      premises [] "Rechtliche Umfangsbindung dieser Vergleichsbeträge ist belegt" bound]
  | .disputed, _ => premises [] "Umfang der übergebenen Sperrenprüfung ist streitig" .disputed
  | _, _ => premises [] "Umfang der übergebenen Sperrenprüfung für genau diese Aufrechnung ist offen" .unknown

def Review.applyTo (r : Review) (f : SetOff.Facts) : SetOff.Facts :=
  let suitable := f.context.established && r.context.matches f.current.claims f.current.atTime &&
    r.context.asOf ≤ f.asOf
  let cleared := if suitable then
    let extent := r.matchesExtent f
    if extent.established then evidenceOf r.clearance
    else if extent.gaps.any (fun p => p.evidence == .disputed) then .disputed else .unknown
    else .unknown
  { f with current := { f.current with externalRestrictionsCleared := cleared } }

def Review.applyHistorically (r : Review) (first : SetOff.FirstPosition) (asOf : Tick) : SetOff.FirstPosition :=
  let p := first.position
  let bound := r.context.matches p.claims p.atTime && r.context.asOf ≤ asOf
  let cleared := match r.context.extent with
    | .entire .yes => if bound then evidenceOf r.clearance else .unknown
    | .entire .disputed | .disputed => .disputed
    | _ => .unknown
  { first with position := { p with externalRestrictionsCleared := cleared } }

structure PlaceLoss where
  claims : SetOff.Claims
  atTime : Tick
  affectedParty : String
  damage : Occurrence
  cannotReceiveAtDesignatedPlace : Evidence := .unknown
  cannotPerformAtDesignatedPlace : Evidence := .unknown
  actualOffsetCausedMissingPlacePerformance : Evidence := .unknown
  lossCausedByThatDifference : Evidence := .unknown
  deriving Repr

def PlaceLoss.applies (loss : PlaceLoss) (r : Review) (f : SetOff.Facts) : Guard :=
  let c := r.context
  if !c.matches loss.claims loss.atTime then
    premises [placeLossSource] "Schaden durch ausgebliebene Ortsleistung in genau diesem Forderungspaar ist offen" .unknown
  else .all [
    c.scope [placeLossSource], r.places.different c, (r.applyTo f).extinction,
    .check "Anspruch auf Ersatz wird für den anderen Teil dieser Aufrechnung geprüft"
      (loss.affectedParty == c.claims.active.debtor),
    loss.damage.observed c.asOf "Tatsächlicher Schaden des anderen Teils" [placeLossSource],
    .check "Der zugeordnete Schaden liegt bei oder nach der konkreten Aufrechnung" (c.atTime ≤ loss.damage.atTime),
    .any [premises [placeLossSource] "Der andere Teil kann die Leistung nicht am vorgesehenen Ort erhalten" loss.cannotReceiveAtDesignatedPlace,
      premises [placeLossSource] "Der andere Teil kann die eigene Leistung nicht am vorgesehenen Ort bewirken" loss.cannotPerformAtDesignatedPlace],
    premises [placeLossSource] "Gerade die tatsächlich bewirkte Aufrechnung hat die Ortsleistung verhindert"
      loss.actualOffsetCausedMissingPlacePerformance,
    premises [placeLossSource] "Der bezeichnete Schaden ist durch das Ausbleiben der Ortsleistung verursacht" loss.lossCausedByThatDifference]

private def finding (r : Review) (id outcome : String) (sources : List String) (guard : Guard) : Branch String :=
  let qualified := Guard.all [r.context.scope sources, guard]
  ⟨id, sources, r.context.claims.subject, outcome, qualified, if qualified.established then some r.context.atTime else none⟩

def Review.rules (r : Review) (offset : Option SetOff.Facts := none) (loss : Option PlaceLoss := none) : List (Branch String) :=
  let c := r.context
  [finding r "different-places-alone-do-not-bar-setoff" "Verschiedene Leistungs- oder Ablieferungsorte schließen die Aufrechnung für sich genommen nicht aus."
      [differentPlacesSource] (r.places.different c),
   finding r "place-based-compensation-for-proved-loss" "Der Aufrechnende ersetzt den dem anderen Teil infolge der verhinderten Ortsleistung entstandenen Schaden."
      [placeLossSource] (match offset, loss with
       | some f, some damage => damage.applies r f
       | _, _ => premises [placeLossSource] "Tatsächlich bewirkte Aufrechnung und dadurch verursachter Ortsschaden sind offen" .unknown),
   finding r "fixed-place-time-presumption-bars-setoff" "Aus der für diese Leistung bindenden Orts- und Zeitvereinbarung folgt im Zweifel ein Aufrechnungsausschluss bei anderem Leistungsort."
      [appointedPlaceSource] r.appointedPlaceBars,
   finding r "seizure-bars-after-later-acquisition" "Der Schuldner erwarb seine Gegenforderung nach wirksamer Beschlagnahme der Hauptforderung."
      [seizureAcquisitionSource] r.lateAcquisitionBars,
   finding r "seizure-bars-on-doubly-later-maturity" "Die Gegenforderung ist erst nach der Beschlagnahme und später als die Hauptforderung fällig geworden."
      [seizureMaturitySource] r.lateMaturityBars,
   finding r "intentional-tort-passive-claim-bars-setoff" "Die geprüfte Hauptforderung aus einer vorsätzlich begangenen unerlaubten Handlung sperrt die Aufrechnung."
      [tortSource] (r.tort.bars c),
   finding r "unattachable-passive-portion-bars-setoff" "Der geprüfte unpfändbare Teil der Hauptforderung sperrt die Aufrechnung im Umfang des Pfändungsschutzes."
      [protectedSource] r.attachabilityBars,
   finding r "related-fund-contribution-removes-attachability-bar" "Geschuldete Beiträge können gegen die belegt erfasste Kassenleistung aufgerechnet werden, soweit kein eigenständiges Hindernis greift."
      [protectedSource, contributionSource] (.all [r.attachment.unattachable c, r.attachment.exception c]),
   finding r "different-public-treasuries-bar-setoff" "Gegen die Hauptforderung des genannten öffentlichen Rechtsträgers sperren verschiedene rechtlich zuständige Kassen die Aufrechnung."
      [treasurySource] r.treasuryBars,
   finding r "matching-public-treasury-passes-that-particular-test" "Die Haupt- und Gegenforderung sind derselben Kasse zugeordnet. Damit ist die besondere Kassenanforderung erfüllt."
      [treasurySource] (.all [r.treasury.applicable c, r.treasury.sameTreasury c])]

namespace Examples

private def dated (label : String) (t : Tick) : Occurrence := ⟨label, t, .yes⟩
private def recorded (a : α) : Record α := ⟨some a, .yes⟩
private def absent : Record α := ⟨none, .yes⟩
private def unresolved (g : Guard) : Bool := !g.established && !g.established false

private def dues : SetOff.Claims :=
  ⟨⟨"Erstattungsanspruch E", "Geldbetrag", "Verhältnis E", "Tannstadt", "Alma"⟩,
   ⟨"Zahlungsanspruch H", "Geldbetrag", "Verhältnis H", "Alma", "Tannstadt"⟩⟩

private def whole : Extent := .entire .yes
private def c : Context := ⟨dues, 40, 60, whole, .yes⟩
private def otherActive : SetOff.Claims :=
  { dues with active := { dues.active with obligation := "Andere Gegenforderung" } }

private def places : PlaceReview := ⟨dues, 40, .found "Hafen", .found "Markt", .no⟩

private def appointment : Appointment :=
  ⟨dues, 40, .yes, .found 40, .found "Markt", .yes, .doubtAboutSetOffAgainstOtherPlace .yes⟩

private def seizure : Seizure := ⟨dues, "Pfändungsbeschluss P", dated "Zustellung an Drittschuldner" 25,
  .yes, .found 24, .found 32, .found 31, whole⟩

private def tort : TortReview := ⟨dues, 40, .no, .no, whole⟩
private def attachable : AttachmentReview := ⟨dues, 40, .no, .noneOfThese, .no, .no, whole⟩
private def safeguarded : AttachmentReview := { attachable with passiveUnattachableInAssessedScope := .yes }
private def miners : AttachmentReview := { safeguarded with
  fundKind := .miners
  passiveIsBenefitFromThatFund := .yes
  activeIsRelatedContributionOwed := .yes }

private def other : TreasuryReview := ⟨dues, 40, .other, .unknown, .unknown⟩
private def municipality : TreasuryReview := ⟨dues, 40, .municipality, .found "Zentrale Stadtkasse", .found "Zentrale Stadtkasse"⟩
private def separateCash : TreasuryReview := { municipality with paysActiveClaim := .found "Fremde Kasse" }

private def base : Review := ⟨c, places, absent, absent, tort, attachable, other, .yes⟩

private def position : SetOff.Position := ⟨dues, 40, .yes, .yes, .yes, .yes, .yes, .no, .no, .unknown⟩
private def assertion : SetOff.Notice :=
  ⟨dues, "Aufrechnung A", "Alma", "Tannstadt", dated "Tatsächliche Abgabe" 38, dated "Rechtlicher Zugang" 40,
    .yes, .yes, .unconditionalWithoutTime .yes⟩
private def offset : SetOff.Facts :=
  ⟨"Beurteilte Aufrechnung", "Frühere Aufrechnungslage und tatsächlicher Zugang belegt", position, 60, .yes,
    some assertion,
    some ⟨{ position with atTime := 31, externalRestrictionsCleared := .yes }, .yes⟩,
    some ⟨dues, 40, "Cent", .found 8000, .found 10000, .yes, .yes⟩⟩

private def loss : PlaceLoss := ⟨dues, 40, "Tannstadt", dated "Festgestellter Schaden" 45, .yes, .no, .yes, .yes⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

theorem distinctPlacesClearThisRuleUnlessBothFixedTermsAndDoubtAreEstablished :
  (places.different c).established ∧ base.clearance.established ∧
  ({ base with appointment := recorded appointment }).appointedPlaceBars.established ∧
  ({ base with appointment := recorded appointment }).clearance.established false ∧
  ({ base with appointment := recorded { appointment with bindingAgreementForBoth := .no } }).clearance.established ∧
  ({ base with appointment := recorded { appointment with reading := .expresslyPermitsThisSetOff .yes } }).clearance.established ∧
  unresolved ({ base with appointment := recorded { appointment with agreedTime := .unknown } }).clearance ∧
  ({ base with
    appointment := recorded appointment
    places := { places with activeLegalPlace := .found "Markt", distinctDeliveryPlaces := .yes }
  }).clearance.established := by decide

theorem compensationNeedsActualOffsetAndLossFromTheMissedPlace :
  (base.applyTo offset).extinction.established ∧ (loss.applies base offset).established ∧
  (loss.applies base { offset with notice := some { assertion with receiver := "Caro" } }).established false ∧
  (({ loss with lossCausedByThatDifference := .no }).applies base offset).established false ∧
  (({ loss with damage := dated "Früherer Schaden" 35 }).applies base offset).established false ∧
  (loss.applies { base with appointment := recorded appointment } offset).established false := by decide

theorem seizureHasTwoIndependentAndStrictChronologicalPaths :
  ({ base with seizure := recorded seizure }).lateAcquisitionBars.established false ∧
  ({ base with seizure := recorded seizure }).lateMaturityBars.established ∧
  ({ base with seizure := recorded { seizure with acquiringActive := .found 26, maturingActive := .found 30 } }).lateAcquisitionBars.established ∧
  ({ base with seizure := recorded { seizure with maturingActive := .found 31 } }).clearance.established ∧
  ({ base with seizure := recorded { seizure with maturingActive := .found 25 } }).clearance.established ∧
  ({ base with seizure := recorded { seizure with seized := dated "Danach zugestellt" 46 } }).clearance.established ∧
  unresolved ({ base with seizure := recorded { seizure with maturingPassive := .unknown } }).clearance := by decide

theorem foreignTimingDoesNotDisproveAProperlyBoundAppointmentOrSeizure :
  let r := { base with seizure := recorded { seizure with claims := otherActive } }
  unresolved r.lateAcquisitionBars ∧ unresolved r.lateMaturityBars ∧ unresolved r.clearance ∧
  unresolved ({ base with
    appointment := recorded appointment
    places := { places with claims := otherActive, passiveLegalPlace := .found "Anderer Ort" }
  }).appointedPlaceBars ∧
  ({ r with seizure := recorded { seizure with claims := otherActive, maturingPassive := .found 46 } }).lateMaturityBars.established false := by decide

theorem intentionalTortGuardReadsThePassiveClaimAndTheSpecifiedExtent :
  base.clearance.established ∧
  (base.tort.bars c).established false ∧
  ({ base with tort := { tort with passiveArisesFromTort := .yes, passiveTortWasIntentional := .yes } }).clearance.established false ∧
  ({ base with tort := { tort with passiveArisesFromTort := .yes, passiveTortWasIntentional := .no } }).clearance.established ∧
  unresolved (({ tort with
    claims := ⟨dues.passive, dues.active⟩, passiveArisesFromTort := .yes, passiveTortWasIntentional := .yes
  }).bars c) := by decide

theorem contributionExceptionIsLimitedToTheCorrectBenefitsAndClaimScope :
  ({ base with attachment := safeguarded }).attachabilityBars.established ∧
  ({ base with attachment := miners }).attachabilityBars.established false ∧
  ({ base with attachment := miners }).clearance.established ∧
  ({ base with attachment := { miners with activeIsRelatedContributionOwed := .no } }).attachabilityBars.established ∧
  unresolved ({ base with attachment := { miners with passiveIsBenefitFromThatFund := .unknown } }).attachabilityBars ∧
  unresolved (({ miners with assessedExtent := .money 8000 10000 "Cent" .yes }).exception c) := by decide

theorem listedPublicCreditorsRequireLegallyIdenticalTreasuries :
  ({ base with treasury := municipality }).clearance.established ∧
  ({ base with treasury := separateCash }).treasuryBars.established ∧
  ({ base with treasury := { separateCash with passiveCreditorCategory := .other } }).clearance.established ∧
  unresolved ({ base with treasury := { municipality with paysActiveClaim := .unknown } }).clearance ∧
  unresolved ({ base with treasury := { municipality with atTime := 39 } }).clearance := by decide

theorem certificateAdapterKeepsDifferentAmountsAndLaterDocketsOpen :
  let slice := Extent.money 8000 10000 "Cent" .yes
  let r := { base with
    context := { c with extent := slice }
    tort := { tort with assessedExtent := slice }
    attachment := { attachable with assessedExtent := slice } }
  (r.applyTo offset).current.externalRestrictionsCleared = .yes ∧
  (r.applyTo { offset with amounts := some ⟨dues, 40, "Cent", .found 9000, .found 10000, .yes, .yes⟩ }).current.externalRestrictionsCleared = .unknown ∧
  (r.applyTo { offset with asOf := 50 }).current.externalRestrictionsCleared = .unknown ∧
  (({ base with context := { c with atTime := 39 } }).applyTo offset).current.externalRestrictionsCleared = .unknown := by decide

private def demo (id description : String) (r : Review) (actual : Option SetOff.Facts := none)
    (damage : Option PlaceLoss := none) : PackageCase :=
  ⟨"sor-" ++ id, description, r.rules actual damage, some r.context.asOf, [], []⟩

private def grouped : List PackageCase := [
  demo "places-differ" "Die Gegenleistung ist am Hafen und die Hauptleistung am Markt zu erbringen. Eine vertragliche Bindung von Ort und Zeit ist nicht festgestellt und die Akte enthält eine abschließende negative Feststellung dazu." base,
  demo "fixed-time-place-silent" "Die bindende Vereinbarung nennt Ort Markt und Zeit t40. Die andere Forderung ist am Hafen zu erfüllen. Wie die Parteien eine solche Aufrechnung behandeln, bleibt nach Auslegung zweifelhaft."
    { base with appointment := recorded appointment },
  demo "fixed-but-explicitly-permitted" "Die bindende Orts- und Zeitvereinbarung lässt die konkrete Aufrechnung trotz anderem Leistungsort ausdrücklich zu."
    { base with appointment := recorded { appointment with reading := .expresslyPermitsThisSetOff .yes } },
  demo "only-time-place-not-both" "Für genau die betroffene Leistung ist kein bindender kombinierter Termin mit bestimmtem Ort vereinbart."
    { base with appointment := recorded { appointment with bindingAgreementForBoth := .no } },
  demo "fixed-time-still-open" "Eine Bindung an einen bestimmten Ort ist bekannt. Ob ein bestimmter Zeitpunkt verbindlich festgelegt wurde, bleibt offen."
    { base with appointment := recorded { appointment with agreedTime := .unknown } },
  demo "places-from-another-pair" "Eine für die Hauptleistung bindende Orts- und Zeitvereinbarung ist belegt. Der abweichende Ortsbeleg gehört zu einem anderen Forderungspaar."
    { base with
      appointment := recorded appointment
      places := { places with claims := otherActive, passiveLegalPlace := .found "Anderer Ort" } },
  demo "only-delivery-places-differ" "Beide Forderungen haben denselben Leistungsort. Die verschiedenen Ablieferungsorte genügen für die Orts- und Zeitvermutung nicht."
    { base with
      appointment := recorded appointment
      places := { places with activeLegalPlace := .found "Markt", distinctDeliveryPlaces := .yes } },
  demo "actual-place-loss" "Die wirksame Aufrechnung geht um t40 zu. Gerade deswegen kann der andere Teil seine Leistung am bestimmten Ort nicht erhalten. Daraus entsteht t45 der bezeichnete Schaden."
    base (some offset) (some loss),
  demo "earlier-loss" "Der Schaden liegt vor der Aufrechnung. Das erhaltene Ereignis kann den konkreten Aufrechnungsschaden im Modell nicht tragen."
    base (some offset) (some { loss with damage := dated "Zeitlich früherer Schaden" 38 }),
  demo "no-place-causation" "Die Aufrechnung ist bewirkt. Der bezeichnete Schaden beruht nach Feststellung anderweitig und wurde nicht durch die ausbleibende Ortsleistung verursacht."
    base (some offset) (some { loss with lossCausedByThatDifference := .no }),
  demo "seizure-later-acquisition" "Die Hauptforderung ist ab t25 beschlagnahmt und die Gegenforderung wird t26 erworben."
    { base with seizure := recorded { seizure with acquiringActive := .found 26, maturingActive := .found 30 } },
  demo "seizure-active-matures-later" "Erwerb t24 liegt vor der wirksamen Beschlagnahme t25. Die Gegenforderung wird t32 und die Hauptforderung t31 fällig."
    { base with seizure := recorded seizure },
  demo "seizure-same-maturity" "Beide Forderungen werden am exakt selben rechtlichen Zeitpunkt t31 fällig. Die Gegenforderung ist vor der Beschlagnahme erworben."
    { base with seizure := recorded { seizure with maturingActive := .found 31 } },
  demo "seizure-passive-maturity-missing" "Die Gegenforderung ist t32 fällig und vor der Beschlagnahme erworben. Wann die Hauptforderung fällig geworden ist, fehlt."
    { base with seizure := recorded { seizure with maturingPassive := .unknown } },
  demo "seizure-active-facts-from-another-pair" "Wirksam beschlagnahmt ist gerade die Hauptforderung. Die beigefügten Erwerbs- und Fälligkeitsbelege betreffen eine andere Gegenforderung."
    { base with seizure := recorded { seizure with claims := otherActive } },
  demo "seizure-after-exercise" "Die wirkliche und rechtlich einschlägige Beschlagnahme der Hauptforderung tritt erst in t46 nach der Aufrechnung t40 ein."
    { base with seizure := recorded { seizure with seized := dated "Spätere Zustellung" 46 } },
  demo "intentional-passive" "Die Hauptforderung stammt im geprüften Umfang aus einer vorsätzlich begangenen unerlaubten Handlung."
    { base with tort := { tort with passiveArisesFromTort := .yes, passiveTortWasIntentional := .yes } },
  demo "negligent-passive" "Die Hauptforderung stammt aus einer unerlaubten Handlung. Vorsatz ist für den Rechtsgrund verneint."
    { base with tort := { tort with passiveArisesFromTort := .yes, passiveTortWasIntentional := .no } },
  demo "intentional-only-on-other-side" "Die Prüfung des Anspruchspaars hat ergeben, dass der Rechtsgrund der Hauptforderung kein vorsätzliches Delikt ist. Ein vorsätzlicher Anspruch auf der anderen Seite trägt keine Sperre."
    base,
  demo "unattachable-part" "Die Prüfung betrifft ausschließlich den als unpfändbar belegten Teilbetrag. Eine einschlägige Kasse oder Versicherungsleistung ist ausdrücklich verneint."
    { base with
      context := { c with extent := .money 8000 10000 "Cent" .yes }
      attachment := { safeguarded with assessedExtent := .money 8000 10000 "Cent" .yes }
      tort := { tort with assessedExtent := .money 8000 10000 "Cent" .yes } },
  demo "contribution-exception" "Die Hauptforderung besteht in einer unpfändbaren Hebung aus der Knappschaftskasse. Die Gegenforderung sind geschuldete einschlägige Beiträge."
    { base with attachment := miners },
  demo "benefit-other-counterclaim" "Die unpfändbare Knappschaftsleistung steht fest. Als Gegenforderung dient eine andere Schuld ohne Bezug zur Beitragspflicht."
    { base with attachment := { miners with activeIsRelatedContributionOwed := .no } },
  demo "fund-payment-open" "Ob die unpfändbare Hauptforderung gerade die bezeichnete Hebung aus der Kasse ist, bleibt offen."
    { base with attachment := { miners with passiveIsBenefitFromThatFund := .unknown } },
  demo "same-municipal-treasury" "Die Hauptforderung steht einer Gemeinde zu. Die rechtlich zuständige Empfangskasse begleicht auch die Gegenforderung."
    { base with treasury := municipality },
  demo "different-municipal-treasuries" "Die Gemeinde ist Gläubigerin der Hauptforderung. Die entscheidenden Kassen sind rechtlich verschieden."
    { base with treasury := separateCash },
  demo "public-cash-office-open" "Die Empfangskasse der Gemeinde steht fest. Welche Kasse die Gegenforderung berichtigen muss, ist offen."
    { base with treasury := { municipality with paysActiveClaim := .unknown } }]

def cases : List PackageCase := grouped

end Examples

def package : Package := ⟨"set-off-restrictions", "Leistungsorte, Beschlagnahme und Aufrechnungssperren (§§ 391–395 BGB)", Examples.cases⟩

end GermanLegalLean.BGB.SetOffRestrictions
