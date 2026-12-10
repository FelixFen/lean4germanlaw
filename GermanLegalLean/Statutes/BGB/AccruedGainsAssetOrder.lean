import GermanLegalLean.Statutes.BGB.AccruedGainsJudicialRelief

namespace GermanLegalLean.BGB.AccruedGainsAssetOrder

open FamilySupport AccruedGainsValuation AccruedGainsClaim AccruedGainsJudicialRelief
open MarriageImpediments (Key)
open KinshipAndParentage (Event)
open Std.Internal (Rat)

abbrev orderSource := "bgb.1383.1.1.court-can-substitute-identified-assets-on-creditors-motion"
abbrev specifiedCreditSource := "bgb.1383.1.1.order-sets-amount-to-be-credited"
abbrev identifyAssetsSource := "bgb.1383.2.1.creditor-identifies-assets-in-application"
abbrev commonLitigationSource := "bgb.1383.3.1.procedure-in-pending-litigation-applies"
abbrev divorceCutoffSource := "bgb.1384.1.use-date-of-pendency-of-divorce-petition-for-calculation"
abbrev divorceClaimAmountSource := "bgb.1384.1.use-date-of-pendency-for-amount-of-equalization-claim"

structure TransferAsset where
  id : String
  debtor : String
  ownedByDebtorAtReview : Evidence := .unknown
  deriving Repr

def TransferAsset.bound (a : TransferAsset) (b : ClaimBase) : Guard := .all [
  .check "Der zu übertragende Gegenstand ist bestimmt und dem Schuldner dieser Forderung zugeordnet"
    (!a.id.isEmpty && a.debtor == b.review.debtor.schedule.scope.person),
  fact orderSource "Der bezeichnete Vermögensgegenstand gehört im Prüfzeitpunkt dem Schuldner"
    a.ownedByDebtorAtReview]

structure TransferMotion where
  motion : Motion
  assets : List TransferAsset
  statedInThisMotion : Evidence := .unknown
  litigation : Litigation
  necessaryToAvoidGrossInequityToCreditor : Evidence := .unknown
  canReasonablyBeExpectedOfDebtor : Evidence := .unknown
  deriving Repr

def TransferMotion.identifies (m : TransferMotion) (b : ClaimBase) : Guard := .all [
  m.motion.filedBy b b.review.creditor.schedule.scope.person identifyAssetsSource,
  .check "Mindestens ein konkreter Vermögensgegenstand ist im Antrag einzeln bezeichnet"
    (!m.assets.isEmpty && m.assets.all (!·.id.isEmpty) && (m.assets.map (·.id)).Nodup),
  fact identifyAssetsSource "Die einzeln bezeichneten Gegenstände ergeben sich aus genau diesem Antrag" m.statedInThisMotion]

def TransferMotion.authorized (m : TransferMotion) (b : ClaimBase) : Guard := .all [
  m.identifies b,
  m.litigation.procedureFits m.motion commonLitigationSource,
  .all (m.assets.map (·.bound b)),
  fact orderSource "Die gegenständliche Leistung ist notwendig, um eine grobe Unbilligkeit für den Gläubiger zu vermeiden"
    m.necessaryToAvoidGrossInequityToCreditor,
  fact orderSource "Die Übertragung der bezeichneten Gegenstände ist dem Schuldner zumutbar"
    m.canReasonablyBeExpectedOfDebtor]

def TransferMotion.rules (m : TransferMotion) (b : ClaimBase) : List (Branch String) :=
  let subject := m.motion.portion.subject b ++ " / " ++ m.motion.id
  [emit "familiengericht-kann-vermoegensgegenstaende-zur-uebertragung-zuordnen" subject
    "Das Familiengericht kann auf Antrag des Gläubigers die Übertragung der bezeichneten Gegenstände unter Anrechnung auf die Ausgleichsforderung anordnen."
    [orderSource] (m.authorized b) m.motion.filed.time,
   emit "gegenstaende-im-uebertragungsantrag-bezeichnet" subject
    "Der Gläubiger hat die Gegenstände, deren Übertragung er begehrt, im Antrag einzeln bezeichnet."
    [identifyAssetsSource] (m.identifies b) m.motion.filed.time,
   emit "uebertragungsantrag-im-anhaengigen-rechtsstreit-geprueft" subject
    "Die für den Übertragungsantrag erforderliche Zuordnung zum Rechtsstreit ist nach entsprechender Anwendung von § 1382 Absatz 5 belegt."
    [commonLitigationSource] (.all [m.motion.filedBy b b.review.creditor.schedule.scope.person commonLitigationSource,
      m.litigation.procedureFits m.motion commonLitigationSource]) m.motion.filed.time]

structure TransferOrder where
  application : String
  decree : String
  decided : Event
  specificAssets : List String
  amountCredited : Option Rat := none
  fixedByFamilyCourtForThisTransfer : Evidence := .unknown
  partialTransferNecessary : Evidence := .unknown
  partialTransferReasonable : Evidence := .unknown
  orderLegallyEffective : Evidence := .unknown
  deriving Repr

def TransferOrder.issued (o : TransferOrder) (m : TransferMotion) (b : ClaimBase) : Guard :=
  let selected := m.assets.filter (fun asset => o.specificAssets.contains asset.id)
  let resolved := if selected.length == m.assets.length then m else
    {m with
      assets := selected
      necessaryToAvoidGrossInequityToCreditor := o.partialTransferNecessary
      canReasonablyBeExpectedOfDebtor := o.partialTransferReasonable}
  .all [m.identifies b,resolved.authorized b,
    .check "Der Beschluss betrifft diesen Antrag und mindestens einen der darin bezeichneten Gegenstände"
      (o.application == m.motion.id && !o.decree.isEmpty && !o.specificAssets.isEmpty &&
        o.specificAssets.all (fun name => m.assets.any (·.id == name)) && o.specificAssets.Nodup),
    o.decided.byCutoff specifiedCreditSource "Die konkret zugeordnete gerichtliche Entscheidung erging im Prüfzeitraum" b.asOf,
    match m.motion.filed.time,o.decided.time with
    | some filedAt,some decidedAt => .check "Die gerichtliche Entscheidung folgt der Antragstellung" (filedAt ≤ decidedAt)
    | _,_ => gap specifiedCreditSource "Antrag und gerichtliche Entscheidung sind in zeitlicher Reihenfolge zugeordnet"]

def TransferOrder.credit (o : TransferOrder) (m : TransferMotion) (b : ClaimBase) : Guard := .all [
  o.issued m b,
  fact specifiedCreditSource "Die Höhe des Anrechnungsbetrags ist im konkret zugeordneten gerichtlichen Beschluss festgesetzt"
    o.fixedByFamilyCourtForThisTransfer,
  match o.amountCredited with
  | some value => .check "Der festgesetzte Anrechnungsbetrag ist bestimmt und nicht negativ" (0 ≤ value)
  | none => gap specifiedCreditSource "Der im Beschluss festgesetzte Anrechnungsbetrag ist der Höhe nach belegt"]

def TransferOrder.rules (o : TransferOrder) (m : TransferMotion) (b : ClaimBase) : List (Branch String) :=
  let subject := m.motion.portion.subject b ++ " / " ++ o.decree
  let text := match o.amountCredited with
    | some value => s!"Im Beschluss ist der auf die Ausgleichsforderung anzurechnende Betrag mit {value} festgesetzt."
    | none => "Die gerichtliche Entscheidung muss den auf die Ausgleichsforderung anzurechnenden Betrag festsetzen."
  [emit "wirksame-anordnung-verpflichtet-zur-gegenstandsuebertragung" subject
    "Der wirksame Beschluss verpflichtet den Schuldner, die bezeichneten Gegenstände unter Anrechnung zu übertragen."
    [orderSource] (.all [o.issued m b,
      fact orderSource "Der zugeordnete familiengerichtliche Beschluss ist für diesen Umfang wirksam" o.orderLegallyEffective]) o.decided.time,
   emit "anrechnungsbetrag-im-beschluss-festzusetzen" subject
    "Das Gericht hat in dieser Entscheidung den auf die Ausgleichsforderung anzurechnenden Betrag festzusetzen."
    [specifiedCreditSource] (o.issued m b) o.decided.time,
   emit "gerichtlicher-uebertragungsbeschluss-setzt-anrechnungsbetrag-fest" subject
    text [specifiedCreditSource] (o.credit m b) o.decided.time]

structure DivorceCutoff where
  marriage : Key
  petition : String
  terminationFile : String
  pending : Event
  divorce : Event
  sameDivorceAndLegallyEffective : Evidence := .unknown
  deriving Repr

def DivorceCutoff.applies (d : DivorceCutoff) (s : Schedule) : Guard := .all [
  s.start divorceCutoffSource,
  s.termination.equalizationApplies s.regime,
  .check "Rechtshängigkeit und Scheidung sind derselben Ehe und einem konkret bezeichneten Gesuch zugeordnet"
    (d.marriage == s.scope.marriage && d.terminationFile == s.termination.docket && !d.petition.isEmpty),
  d.pending.byCutoff divorceCutoffSource "Die Rechtshängigkeit des konkreten Scheidungsantrags ist wirksam eingetreten"
    s.regime.marriage.asOf,
  d.divorce.byCutoff divorceCutoffSource "Die tatsächliche Scheidung ist am Prüfzeitpunkt wirksam"
    s.regime.marriage.asOf,
  fact divorceCutoffSource "Der maßgebliche Antrag ist gerade der Scheidung in diesem Verfahren rechtlich zugeordnet"
    d.sameDivorceAndLegallyEffective,
  match d.pending.time,d.divorce.time with
  | some pendingAt,some endedAt => .all [
    .check "Die Rechtshängigkeit folgt dem Eintritt und geht der tatsächlich beendenden Scheidung voraus"
      (s.entryAt ≤ pendingAt && pendingAt ≤ endedAt && s.termination.ended.time == some endedAt),
    let contradicted := fact divorceCutoffSource "Die belegte Rechtshängigkeit steht im Widerspruch zum anderweitig festgelegten Berechnungsstichtag" .disputed
    match s.cutoff with
    | .divorceProceeding candidate e =>
      if e == .disputed || e == .no || (e == .yes && candidate != pendingAt) then contradicted else .top
    | .earlyApplication _ .yes | .earlyApplication _ .disputed
    | .termination .yes | .termination .disputed | .disputed => contradicted
    | _ => .top]
  | _,_ => gap divorceCutoffSource "Zeit von Rechtshängigkeit und tatsächlicher Beendigung ist bestimmt"]

def DivorceCutoff.effectiveSchedule (d : DivorceCutoff) (s : Schedule) : Option Schedule := do
  if !(d.applies s).established then none else
    let pendingAt ← d.pending.time
    return {s with cutoff := .divorceProceeding pendingAt .yes}

def DivorceCutoff.rules (d : DivorceCutoff) (s : Schedule) : List (Branch String) :=
  let subject := s.scope.marriage.marriage ++ " / " ++ s.scope.person ++ " / " ++ d.petition
  [emit "zugewinnberechnung-knuepft-an-rechtshaengigkeit-an" subject
    "Für die Berechnung des Zugewinns ist im konkret zugeordneten Scheidungsfall die Rechtshängigkeit des Scheidungsantrags maßgeblich."
    [divorceCutoffSource] (d.applies s) d.pending.time,
   emit "hoehe-der-ausgleichsforderung-knuepft-an-rechtshaengigkeit-an" subject
    "Für die Höhe der Ausgleichsforderung tritt in diesem Fall die Rechtshängigkeit an die Stelle der tatsächlichen Beendigung des Güterstands."
    [divorceClaimAmountSource] (d.applies s) d.pending.time]

end GermanLegalLean.BGB.AccruedGainsAssetOrder
