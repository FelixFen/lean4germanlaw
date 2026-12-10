import GermanLegalLean.Statutes.BGB.CommunitySoleManagement

namespace GermanLegalLean.BGB.CommunitySpousesIndividualRights

open FamilySupport CommunitySoleManagement
open KinshipAndParentage (Event)

abbrev inheritanceSource := "bgb.1432.1.1.only-non-managing-heir-determines-inheritance"
abbrev legacySource := "bgb.1432.1.1.only-non-managing-legatee-determines-legacy"
abbrev successionConsentSource := "bgb.1432.1.1.no-manager-consent-for-inheritance-or-legacy"
abbrev compulsoryShareSource := "bgb.1432.1.2.waiver-of-compulsory-share"
abbrev accruedGainsSource := "bgb.1432.1.2.waiver-of-accrued-gains-settlement"
abbrev refuseOfferSource := "bgb.1432.1.2.rejection-of-contractual-offer"
abbrev refuseGiftSource := "bgb.1432.1.2.rejection-of-gift"
abbrev inventorySource := "bgb.1432.2.1.inventory-without-manager-consent"
abbrev pendingSuitSource := "bgb.1433.1.continuation-of-litigation-pending-when-community-began"

inductive SuccessionAsset where
  | inheritance | legacy
  deriving BEq, Repr

inductive SuccessionChoice where
  | acceptance | renunciation
  deriving Repr

def SuccessionChoice.description : SuccessionChoice → String
  | .acceptance => "Annahme"
  | .renunciation => "Ausschlagung"

structure PersonalMatter where
  id : String
  holder : String
  accrual : Event
  allocatedToThisHolder : Evidence := .unknown
  deriving Repr

def PersonalMatter.existsFor (p : PersonalMatter) (name source : String) (atTime : Tick) : Guard := .all [
  .check "Erbrechtliche Position, Anspruch oder Angebot sind dem bezeichneten Ehegatten zugeordnet"
    (!p.id.isEmpty && p.holder == name),
  p.accrual.byCutoff source "Die Stellung oder Empfangslage bestand bis zum Zeitpunkt der Entscheidung" atTime,
  fact source "Der Gegenstand dieser Entscheidung steht rechtlich dem bezeichneten Ehegatten zu" p.allocatedToThisHolder]

inductive PersonalRight where
  | succession (asset : SuccessionAsset) (choice : SuccessionChoice) (matter : PersonalMatter)
  | waiveCompulsoryShare (matter : PersonalMatter)
  | waiveAccruedGains (matter : PersonalMatter)
  | refuseOffer (matter : PersonalMatter)
  | refuseGift (matter : PersonalMatter)
  | recordInventory (asset : SuccessionAsset) (matter : PersonalMatter)
  deriving Repr

def PersonalRight.matter : PersonalRight → PersonalMatter
  | .succession _ _ matter | .waiveCompulsoryShare matter | .waiveAccruedGains matter
  | .refuseOffer matter | .refuseGift matter | .recordInventory _ matter => matter

def PersonalRight.description : PersonalRight → String
  | .succession .inheritance choice _ => choice.description ++ " der Erbschaft"
  | .succession .legacy choice _ => choice.description ++ " des Vermächtnisses"
  | .waiveCompulsoryShare _ => "Verzicht auf den Pflichtteil"
  | .waiveAccruedGains _ => "Verzicht auf den Zugewinnausgleich"
  | .refuseOffer _ => "Ablehnung des Vertragsantrags"
  | .refuseGift _ => "Ablehnung der Schenkung"
  | .recordInventory .. => "Errichtung des Nachlassinventars"

def PersonalRight.source : PersonalRight → String
  | .succession .inheritance .. => inheritanceSource
  | .succession .legacy .. => legacySource
  | .waiveCompulsoryShare _ => compulsoryShareSource
  | .waiveAccruedGains _ => accruedGainsSource
  | .refuseOffer _ => refuseOfferSource
  | .refuseGift _ => refuseGiftSource
  | .recordInventory .. => inventorySource

structure PersonalDecision where
  management : SoleManagement
  principal : String
  action : PersonalRight
  legalKindEstablished : Evidence := .unknown
  deriving Repr

def PersonalDecision.independent (r : PersonalDecision) : Guard :=
  let source := r.action.source
  .all [r.management.authority source,
    .check "Gegenstand der Zuordnung ist die Entscheidung des Ehegatten ohne Gesamtgutsverwaltung"
      (r.principal == r.management.other),
    r.action.matter.existsFor r.principal source r.management.community.reviewedAt,
    fact source "Die konkrete Entscheidung ist dem angegebenen Rechtsgeschäft oder Verfahren rechtlich zugeordnet"
      r.legalKindEstablished,
    match r.action with
    | .recordInventory .legacy _ => .bottom
    | _ => .top]

def PersonalDecision.rules (r : PersonalDecision) : List (Branch String) :=
  let label := r.action.matter.id ++ " / " ++ r.principal
  let time := some r.management.community.reviewedAt
  let pattern := r.action.description
  let permitted := r.independent
  match r.action with
  | .recordInventory .. =>
    [emit "nachlassinventar-ohne-zustimmung-des-verwalters" label
      "Der nicht verwaltende Ehegatte kann für seine angefallene Erbschaft ohne Zustimmung des Verwalters ein Inventar errichten."
      [inventorySource] permitted time]
  | .succession .. =>
    [emit "erbrechtliche-entscheidung-steht-nichtverwaltendem-ehegatten-zu" label
      (pattern ++ " steht allein dem nicht verwaltenden Ehegatten zu.")
      [r.action.source] permitted time,
     emit "keine-verwalterzustimmung-zur-erbrechtlichen-entscheidung" label
      (pattern ++ " erfordert keine Zustimmung des Gesamtgutsverwalters.")
      [successionConsentSource] permitted time]
  | _ =>
    [emit "verzicht-oder-ablehnung-kann-der-nichtverwaltende-ehegatte-vornehmen" label
      (pattern ++ " ist dem anderen Ehegatten zugeordnet. Er benötigt dafür keine Zustimmung des Verwalters.")
      [r.action.source] permitted time]

structure PendingProceeding where
  management : SoleManagement
  continuingParty : String
  docket : String
  pendingBegan : Event
  stillSamePendingProceeding : Evidence := .unknown
  pendingWhenCommunityBeganIfSameTick : Evidence := .unknown
  entitledToContinueUnderApplicableProcedure : Evidence := .unknown
  deriving Repr

def PendingProceeding.atCommencement (r : PendingProceeding) : Guard :=
  let when := r.management.community.agreement.begins
  match r.pendingBegan.time,when.time with
  | some pending,some began =>
    if pending == began then fact pendingSuitSource
      "Der Rechtsstreit war an derselben Zeitmarke bereits bei Eintritt der Gütergemeinschaft anhängig"
      r.pendingWhenCommunityBeganIfSameTick
    else .check "Die rechtliche Anhängigkeit trat vor Beginn dieser Gütergemeinschaft ein" (pending < began)
  | _,_ => gap pendingSuitSource "Eintritt genau dieser Gütergemeinschaft und Anhängigkeit des Streitverfahrens sind zeitlich zugeordnet"

def PendingProceeding.independent (r : PendingProceeding) : Guard := .all [
  r.management.authority pendingSuitSource,
  .check "Rechtsstreit und zur Fortsetzung betroffener nicht verwaltender Ehegatte sind eindeutig bestimmt"
    (!r.docket.isEmpty && r.continuingParty == r.management.other),
  r.pendingBegan.byCutoff pendingSuitSource "Der Rechtsstreit wurde rechtlich anhängig"
    r.management.community.reviewedAt,
  r.atCommencement,
  fact pendingSuitSource "Es wird derselbe seitdem fortbestehende Rechtsstreit beurteilt" r.stillSamePendingProceeding,
  fact pendingSuitSource "Der Ehegatte ist Beteiligter, der nach den Verfahrensregeln zur Fortsetzung des konkreten Streits in Betracht kommt"
    r.entitledToContinueUnderApplicableProcedure]

def PendingProceeding.rule (r : PendingProceeding) : Branch String :=
  emit "anfaenglich-anhaengigen-rechtsstreit-ohne-verwalterzustimmung-fortsetzen" (r.docket ++ " / " ++ r.continuingParty)
    "Der nicht verwaltende Ehegatte kann den beim Eintritt in die Gütergemeinschaft anhängigen Rechtsstreit ohne Zustimmung des Verwalters fortsetzen."
    [pendingSuitSource] r.independent (some r.management.community.reviewedAt)

end GermanLegalLean.BGB.CommunitySpousesIndividualRights
