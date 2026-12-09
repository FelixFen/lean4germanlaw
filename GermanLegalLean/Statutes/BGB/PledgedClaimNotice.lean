import GermanLegalLean.Statutes.BGB.PledgesOnRightsEstablishment
import GermanLegalLean.Statutes.BGB.CommercialPledgeEnforcement

namespace GermanLegalLean.BGB.PledgedClaimNotice

open AvoidanceGrounds (Moment Observation)
open PledgesOnRightsEstablishment (RightAt RightPledgeKey RightPledgeAt)
open CommercialPledgeEnforcement (MarketKind)

abbrev specialRulesSource := "bgb.1279.1.special-rules-for-pledges-on-claims"
abbrev marketSource := "bgb.1279.2.section-1259-applies-correspondingly-to-market-priced-claims"
abbrev noticeSource := "bgb.1280.1.assignment-sufficient-pledge-requires-notice-by-claimholder-to-obligor"

private def premise (label : String) (value : Evidence) (refs : List String) : Guard := .fact label value refs
private def gap (label : String) (refs : List String) : Guard := premise label .unknown refs
private def tick (o : Observation) : Option Tick := o.when?.bind Moment.tick?
private def same (a b : Moment) : Bool := a.noLaterThan b && b.noLaterThan a
private def ordered (x y : Observation) (accept : Moment → Moment → Bool) (label : String) (refs : List String) : Guard :=
  match x, y with
  | .occurred a, .occurred b => .check label (accept a b)
  | .disputed, _ | _, .disputed => premise label .disputed refs
  | .absent, _ | _, .absent => premise label .no refs
  | _, _ => gap label refs

private def matched (keyMatches : Bool) (label : String) (refs : List String) : Guard :=
  if keyMatches then .top else gap label refs

private def emit (id : String) (refs : List String) (subject result : String) (guard : Guard) (t : Option Tick) : Branch String :=
  ⟨id, refs.eraseDups, subject, result, guard, if guard.established then t else none⟩

structure ClaimRelationship where
  key : RightPledgeKey
  creditor : String
  debtor : String
  atTime : Observation
  exactClaimAgainstThisDebtorBelongsToThisCreditor : Evidence := .unknown
  deriving Repr

def ClaimRelationship.qualified (c : ClaimRelationship) (r : RightAt) (refs : List String) : Guard := .all [r.qualified refs,
  matched (c.key == r.key) "Beteiligte gehören genau zur verpfändeten Forderung und ihrem geprüften Umfang" refs,
  .check "Gläubiger und Schuldner der verpfändeten Forderung sind getrennt bestimmt"
    (!c.creditor.isEmpty && !c.debtor.isEmpty && c.creditor != c.debtor),
  ordered c.atTime r.time same "Beteiligte und Forderung sind für denselben maßgeblichen Zeitpunkt geprüft" refs,
  premise "Genau diese Forderung steht dem bezeichneten Gläubiger gegen den bezeichneten Schuldner zu"
    c.exactClaimAgainstThisDebtorBelongsToThisCreditor refs,
  match r.kind with
  | .claimForPerformance => .top
  | .otherRight | .notARight => .bottom
  | .unknown => gap "Pfandgegenstand ist eine Forderung gegen den bezeichneten Verpflichteten" refs
  | .disputed => premise "Forderungseigenschaft des Pfandgegenstands ist streitig" .disputed refs]

structure MarketOfClaim where
  key : RightPledgeKey
  atTime : Observation
  market : MarketKind
  legalMarketClassificationForPreciselyThisClaim : Evidence := .unknown
  deriving Repr

def MarketOfClaim.qualified (m : MarketOfClaim) (c : ClaimRelationship) (p : RightPledgeAt) : Guard :=
  let refs := [marketSource]
  .all [p.guard refs, c.qualified p.right refs,
    matched (m.key == p.key) "Preisbeurteilung betrifft genau die verpfändete Forderung" refs,
    ordered m.atTime p.right.time same "Börsen- oder Marktpreis ist für den maßgeblichen Stichtag beurteilt" refs,
    premise "Die rechtlich einschlägige Preisart dieses Pfandgegenstands ist bestimmt" m.legalMarketClassificationForPreciselyThisClaim refs,
    match m.market with
    | .exchange | .market => .top
    | .neither => .bottom
    | .unknown => gap "Vorliegen eines Börsen- oder Marktpreises für die verpfändete Forderung" refs
    | .disputed => premise "Börsen- oder Marktpreis der verpfändeten Forderung ist streitig" .disputed refs]

structure CommercialClaimQuestion where
  key : RightPledgeKey
  atTime : Observation
  issue : String
  adaptedFormOfSection1259Applicable : Evidence := .unknown
  deriving Repr

def claimSpecialRules (p : RightPledgeAt) (c : ClaimRelationship) (m : MarketOfClaim)
    (q : Option CommercialClaimQuestion := none) : List (Branch String) :=
  let refs := [marketSource]
  let main := m.qualified c p
  [emit "1279-special-rules-for-a-pledged-claim-apply" [specialRulesSource] p.key.subject
     "Für das konkret festgestellte Pfandrecht an der Forderung gelten die besonderen Vorschriften §§ 1280–1290."
     (.all [p.guard [specialRulesSource], c.qualified p.right [specialRulesSource]]) (tick p.right.time),
   emit "1279-corresponding-commercial-enforcement-for-priced-pledged-claim" refs p.key.subject
     "Die Verwertung einer Forderung mit belegtem Börsen- oder Marktpreis folgt auch der entsprechenden Anwendung von § 1259."
     main (tick p.right.time)] ++
  match q with
  | none => []
  | some review =>
    let matchedQuestion := .all [matched (review.key == p.key) "Verwertungsfrage betrifft dieselbe Forderung und Pfandposition" refs,
      ordered review.atTime p.right.time same "Entsprechende Anwendung ist zu diesem Zeitpunkt beurteilt" refs,
      .check "Anwendungsteil des § 1259 ist in dieser konkreten Verwertungsfrage bezeichnet" !review.issue.isEmpty,
      premise "Voraussetzungen und Rechtsfolge des § 1259 sind in der für dieses Forderungspfand rechtlich angepassten Form festgestellt"
        review.adaptedFormOfSection1259Applicable refs]
    [emit "1279-adapted-commercial-pledge-rule-for-the-identified-question" refs review.issue
      "Die für die konkrete Verwertungsfrage bestimmte Anwendung von § 1259 auf die Forderung ist rechtlich geprüft."
      (.all [main, matchedQuestion]) (tick review.atTime)]

inductive TransferMode where
  | assignmentAgreementSuffices (legalClassification : Evidence)
  | differentTransferMechanics (legalClassification : Evidence)
  | unknown | disputed
  deriving Repr

structure ClaimPledgeFormation where
  right : RightAt
  relationship : ClaimRelationship
  act : String
  pledgee : String
  completeApartFromNotice : Observation
  transferMode : TransferMode
  otherNecessaryConstitutionConditionsEstablished : Evidence := .unknown
  deriving Repr

def ClaimPledgeFormation.noticeRequired (f : ClaimPledgeFormation) : Guard :=
  let refs := [noticeSource]
  .all [f.relationship.qualified f.right refs,
    .check "Konkrete Verpfändung und Pfandgläubiger sind bezeichnet" (!f.act.isEmpty && !f.pledgee.isEmpty),
    match f.transferMode with
    | .assignmentAgreementSuffices e => premise "Zur Übertragung gerade dieser Forderung genügt der Abtretungsvertrag" e refs
    | .differentTransferMechanics e => .all [.deny (premise "Die Übertragung verlangt einen anderen Rechtsmechanismus als nur den Abtretungsvertrag" e refs),
        gap "Ob für die Übertragung allein der Abtretungsvertrag genügt" refs]
    | .unknown => gap "Übertragungsmechanismus für die bezeichnete Forderung" refs
    | .disputed => premise "Rechtsmechanismus der Forderungsübertragung ist streitig" .disputed refs]

inductive WhoNotifies where
  | creditor (who : String)
  | agent (who : String) (legalAuthorityToNotifyForCreditor : Evidence)
  | unknown | disputed
  deriving Repr

inductive NoticeTiming where
  | oncePledgeOtherwiseConstituted
  | validAdvanceNoticeForThisAct (legallySufficientBeforeConstitution : Evidence)
  | unknown | disputed
  deriving Repr

structure ClaimPledgeNotice where
  pledge : RightPledgeKey
  act : String
  document : String
  actor : WhoNotifies
  namedCreditor : String
  receivedBy : String
  reached : Observation
  timing : NoticeTiming
  creditorAndDebtorAreStillThoseOfPledgedClaimOnReceipt : Evidence := .unknown
  noticeIdentifiesThisPledgeAndClaim : Evidence := .unknown
  actualLegallySufficientCommunication : Evidence := .unknown
  deriving Repr

def ClaimPledgeNotice.qualifies (n : ClaimPledgeNotice) (f : ClaimPledgeFormation) : Guard :=
  let refs := [noticeSource]
  .all [matched (n.pledge == f.right.key && n.act == f.act)
      "Anzeige betrifft genau diese Forderungsverpfändung" refs,
    .check "Bezeichnete Anzeige nennt den Gläubiger und ist dem Schuldner dieser verpfändeten Forderung zugeordnet"
      (!n.document.isEmpty && n.namedCreditor == f.relationship.creditor && n.receivedBy == f.relationship.debtor),
    n.reached.seen f.right.asOf "Nachweis der rechtlich maßgeblichen Mitteilung an den Schuldner" refs,
    premise "Gläubiger und Schuldner der konkret verpfändeten Forderung sind bei der Anzeige belegt"
      n.creditorAndDebtorAreStillThoseOfPledgedClaimOnReceipt refs,
    premise "Inhalt der Anzeige macht gerade die konkrete Verpfändung dieser Forderung erkennbar" n.noticeIdentifiesThisPledgeAndClaim refs,
    premise "Anzeige ist diesem Schuldner rechtlich hinreichend zugegangen" n.actualLegallySufficientCommunication refs,
    (match n.actor with
    | .creditor who => .check "Anzeige stammt vom Gläubiger der verpfändeten Forderung" (who == f.relationship.creditor)
    | .agent who legal => .all [.check "Der konkret handelnde Vertreter ist bezeichnet" (!who.isEmpty && who != f.relationship.creditor),
        premise "Anzeige ist dem Gläubiger der verpfändeten Forderung durch geprüfte Vertretung zurechenbar" legal refs]
    | .unknown => gap "Anzeige stammt vom Gläubiger oder ist ihm rechtlich zurechenbar" refs
    | .disputed => premise "Rechtlich erheblicher Urheber der Anzeige ist streitig" .disputed refs),
    match n.timing with
    | .oncePledgeOtherwiseConstituted => ordered f.completeApartFromNotice n.reached Moment.noLaterThan
        "Anzeige betrifft eine bei Erreichen des Schuldners im Übrigen bereits vollzogene Verpfändung" refs
    | .validAdvanceNoticeForThisAct e => premise "Für diesen Vorgang genügt eine vorherige Anzeige nach rechtlicher Prüfung" e refs
    | .unknown => gap "Zeitliche Einordnung der Anzeige im Bestellvorgang" refs
    | .disputed => premise "Zeitliche Einordnung der Anzeige ist streitig" .disputed refs]

inductive NoticeState where
  | documented (notice : ClaimPledgeNotice)
  | demonstrablyAbsent (pledge : RightPledgeKey) (act : String) (debtor : String) (through : Observation)
      (noQualifyingNoticeToThisDebtor : Evidence)
  | unknown | disputed
  deriving Repr

private def ClaimPledgeFormation.otherwiseReady (f : ClaimPledgeFormation) : Guard := .all [
  f.completeApartFromNotice.seen f.right.asOf "Nachweislich abgeschlossenes übriges Bestellgeschäft" [noticeSource],
  premise "Alle von der Anzeige getrennten rechtlichen Bestellvoraussetzungen liegen für die bezeichnete Verpfändung vor"
    f.otherNecessaryConstitutionConditionsEstablished [noticeSource]]

def ClaimPledgeFormation.effectUnderSection1280 (f : ClaimPledgeFormation) (n : ClaimPledgeNotice) : Guard :=
  .all [f.noticeRequired, f.otherwiseReady, n.qualifies f]

def ClaimPledgeFormation.failsDueToAbsentNotice (f : ClaimPledgeFormation) (s : NoticeState) : Guard :=
  let refs := [noticeSource]
  .all [f.noticeRequired, f.otherwiseReady,
    match s with
    | .demonstrablyAbsent key act debtor through verified => .all [
        matched (key == f.right.key && act == f.act && debtor == f.relationship.debtor)
          "Negativergebnis betrifft diese konkrete Verpfändung und denselben Schuldner" refs,
        ordered through (.occurred f.right.asOf) same "Fehlen der Anzeige ist bis zum rechtlich maßgeblichen Prüfzeitpunkt belegt" refs,
        if verified == .no then gap "Vollständig ermitteltes Fehlen der erforderlichen Anzeige" refs else
          premise "Vollständige Prüfung belegt das Fehlen einer geeigneten Anzeige" verified refs]
    | .documented n => .all [.deny (n.qualifies f), gap "Ob daneben eine andere geeignete Anzeige vorliegt" refs]
    | .unknown => gap "Fehlende oder vorhandene rechtlich gebotene Anzeige" refs
    | .disputed => premise "Vorliegen der erforderlichen Anzeige ist streitig" .disputed refs]

private def effectiveEvent (f : ClaimPledgeFormation) (n : ClaimPledgeNotice) : Option Tick := do
  let ready ← f.completeApartFromNotice.when?
  let notice ← n.reached.when?
  (if ready.noLaterThan notice then notice else ready).tick?

def noticeRules (f : ClaimPledgeFormation) (s : NoticeState := .unknown) : List (Branch String) :=
  let refs := [noticeSource]
  [emit "1280-notice-required-for-the-identified-assignment-sufficient-claim" refs f.right.key.subject
    "Die Verpfändung genau dieser Forderung erfordert Anzeige des Forderungsgläubigers an den Schuldner."
    f.noticeRequired (tick f.right.time),
   emit "1280-necessary-notice-demonstrably-missing" refs f.right.key.subject
    "Die Verpfändung ist im geprüften Zeitraum unwirksam, weil die notwendige Anzeige gegenüber dem Schuldner nachweislich fehlt."
    (f.failsDueToAbsentNotice s) (f.right.asOf.tick?)] ++
  match s with
  | .documented n =>
    [emit "1280-identified-notice-completes-the-pledge" refs f.right.key.subject
      "Die ansonsten abgeschlossene Forderungsverpfändung kann aufgrund der rechtlich hinreichenden Anzeige gegenüber dem Schuldner Wirkung entfalten."
      (f.effectUnderSection1280 n) (effectiveEvent f n)]
  | _ => []

namespace Examples

open PledgeEnding.Examples (date atDate)

def key : RightPledgeKey := ⟨"Forderungspfand M26", "Marktgängige Forderung aus Darlehen D8", "Gesicherter Kredit K78", "ganzer Forderungsumfang"⟩
def originalCreditor := "Verpfänderin Mara"
def pledgedClaimDebtor := "Darlehensschuldnerin Bonner Bodenbank"
def pledgee := "Pfandgläubiger Emil"
def constitutionTime := atDate 2 11
def rightAt : RightAt := ⟨key, constitutionTime, date 8 25, .claimForPerformance, .yes, .yes⟩
def parties : ClaimRelationship := ⟨key, originalCreditor, pledgedClaimDebtor, constitutionTime, .yes⟩
def formation : ClaimPledgeFormation :=
  ⟨rightAt, parties, "Bestellung M26", pledgee, constitutionTime, .assignmentAgreementSuffices .yes, .yes⟩

def noticeTime := atDate 5 11
def validNotice : ClaimPledgeNotice :=
  ⟨key, formation.act, "Mitteilung M26 der Verpfänderin", .creditor originalCreditor,
    originalCreditor, pledgedClaimDebtor, noticeTime, .oncePledgeOtherwiseConstituted, .yes, .yes, .yes⟩

def priorNotice : ClaimPledgeNotice :=
  {validNotice with reached := atDate 1 11, timing := .validAdvanceNoticeForThisAct .yes}

def pending : NoticeState :=
  .demonstrablyAbsent key formation.act pledgedClaimDebtor (.occurred rightAt.asOf) .yes

def hold : RightPledgeAt := ⟨{rightAt with time := noticeTime}, pledgee, noticeTime, .yes⟩
def partiesAtReview : ClaimRelationship := {parties with atTime := noticeTime}
def market : MarketOfClaim := ⟨key, noticeTime, .market, .yes⟩
def question : CommercialClaimQuestion := ⟨key, noticeTime, "Entsprechend geprüfter Freihandverkauf dieser Forderung", .unknown⟩

private abbrev openGuard (g : Guard) : Prop := g.established = false ∧ g.established false = false

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

theorem market_status_and_adjusted_application_are_separate_from_general_claim_rules :
    let unrated := {market with market := .unknown}
    let noPrice := {market with market := .neither}
    let scope := claimSpecialRules hold partiesAtReview market (some question)
    let specific := scope.find? (·.id == "1279-adapted-commercial-pledge-rule-for-the-identified-question")
    (market.qualified partiesAtReview hold).established = true ∧
    openGuard (unrated.qualified partiesAtReview hold) ∧
    (noPrice.qualified partiesAtReview hold).established false = true ∧
    ((claimSpecialRules hold partiesAtReview noPrice).head?.any Branch.supported) = true ∧
    specific.any (fun b => !b.supported && !(b.guard.established false)) = true := by decide

theorem notice_relates_to_the_pledged_claims_parties_not_the_secured_debt :
    let fromPledgee := {validNotice with actor := .creditor pledgee}
    let otherDebtor := {validNotice with receivedBy := "Schuldner der Sicherungsforderung"}
    let unrelated := {validNotice with pledge := {key with right := "Andere Forderung"}}
    let validAgent := {validNotice with actor := .agent "Bevollmächtigte Tilda" .yes}
    (formation.effectUnderSection1280 validNotice).established = true ∧
    (formation.effectUnderSection1280 validAgent).established = true ∧
    (formation.effectUnderSection1280 fromPledgee).established false = true ∧
    (formation.effectUnderSection1280 otherDebtor).established false = true ∧
    openGuard (formation.effectUnderSection1280 unrelated) ∧
    openGuard (formation.failsDueToAbsentNotice (.documented fromPledgee)) := by decide

theorem absence_and_effect_beginning_require_the_corresponding_known_events :
    let earlyWithoutReview := {priorNotice with timing := .unknown}
    let forOtherTransfer := {formation with transferMode := .differentTransferMechanics .yes}
    formation.noticeRequired.established = true ∧
    (formation.failsDueToAbsentNotice pending).established = true ∧
    openGuard (formation.failsDueToAbsentNotice .unknown) ∧
    openGuard (formation.effectUnderSection1280 earlyWithoutReview) ∧
    (formation.effectUnderSection1280 priorNotice).established = true ∧
    effectiveEvent formation validNotice = tick noticeTime ∧
    effectiveEvent formation priorNotice = tick constitutionTime ∧
    forOtherTransfer.noticeRequired.established false = true := by decide

private def demo (id description : String) (rows : List (Branch String)) : PackageCase :=
  ⟨"CN-" ++ id, description, rows, (date 8 25).tick?, [], []⟩

def cases : List PackageCase := [
  demo "1279-CLAIM-WITH-MARKET-PRICE"
    "Das Pfandrecht an der konkret bezeichneten Forderung aus dem Darlehen D8 ist festgestellt. Für denselben Zeitpunkt ist ein einschlägiger Marktpreis belegt. Die konkrete angepasste Prüfung des Freihandverkaufs steht noch aus."
    (claimSpecialRules hold partiesAtReview market (some question)),
  demo "1279-UNPRICED-CLAIM-KEEPS-SPECIAL-RULES"
    "Das Pfandrecht an der bezeichneten Forderung besteht. Weder ein Börsen- noch ein Marktpreis ist nach der konkreten rechtlichen Beurteilung gegeben."
    (claimSpecialRules hold partiesAtReview {market with market := .neither}),
  demo "1280-NOTICE-REACHES-OBLIGOR-AFTER-FORMATION"
    "Die sonstigen Bestellvoraussetzungen liegen am 11. Februar vor. Am 11. Mai erreicht die rechtlich hinreichende Anzeige der Forderungsinhaberin den Schuldner gerade dieser Forderung."
    (noticeRules formation (.documented validNotice)),
  demo "1280-QUALIFIED-ADVANCE-NOTICE"
    "Die Anzeige erreicht den Forderungsschuldner vor dem sonstigen Vollzug der Verpfändung. Für genau diesen Vorgang wird ihre zeitliche Eignung positiv vorgegeben. Der übrige Bestellvorgang wird erst später abgeschlossen."
    (noticeRules formation (.documented priorNotice)),
  demo "1280-WRONG-PLEDGEE-AS-SENDER"
    "Der Pfandgläubiger sendet eine eigene Mitteilung. Eine rechtliche Zurechnung zur Forderungsinhaberin ist für diesen Vorgang nicht belegt."
    (noticeRules formation (.documented {validNotice with actor := .creditor pledgee})),
  demo "1280-WRONG-DEBTOR-AS-ADDRESSEE"
    "Die Erklärung richtet sich an den Schuldner der Sicherungsforderung. Empfänger einer hinreichenden Anzeige muss der Schuldner der verpfändeten Forderung sein."
    (noticeRules formation (.documented {validNotice with receivedBy := "Schuldner der Sicherungsforderung"})),
  demo "1280-PROVEN-ABSENCE-OF-NOTICE"
    "Die sonstigen Bestellvoraussetzungen sind erfüllt. Bis zum Beurteilungszeitpunkt ist das Fehlen einer geeigneten Anzeige gegenüber dem richtigen Schuldner ausdrücklich festgestellt."
    (noticeRules formation pending),
  demo "1280-UNKNOWN-NOTICE"
    "Die übrige Bestellung ist belegt. Zum Vorliegen oder Fehlen einer rechtlich hinreichenden Anzeige liegt keine Feststellung vor."
    (noticeRules formation)]

end Examples

def package : Package := ⟨"pledged-claim-notice", "Pfandrecht an einer Forderung und Anzeige an den Schuldner §§ 1279–1280 BGB", Examples.cases⟩

end GermanLegalLean.BGB.PledgedClaimNotice
