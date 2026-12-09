import GermanLegalLean.Statutes.BGB.GiftDefectLiability

namespace GermanLegalLean.BGB.GiftRevocationGrounds

open AvoidanceGrounds (Moment Observation)
open GiftAgreementAndForm (GiftRef Review)
open GiftDefectLiability (GiftEvidence fact sameGift sameTime compareEvents)

abbrev donorSource := "bgb.530.1.1.severe-misconduct-and-gross-ingratitude"
abbrev killingSource := "bgb.530.2.1.heir-deliberate-unlawful-killing"
abbrev obstructionSource := "bgb.530.2.1.heir-deliberate-unlawful-prevention-of-revocation"

inductive MisconductTarget where
  | donor (person : String)
  | closeRelative (person : String) (legallyCloseRelativeOfThisDonor : Evidence)
  | other | unresolved | disputed
  deriving Repr

def MisconductTarget.qualifies (s : MisconductTarget) (r : Review) : Guard :=
  match s with
  | .donor person => .check "Die konkrete Verfehlung richtet sich gegen den bezeichneten Schenker"
      (!person.isEmpty && person == r.ref.donor)
  | .closeRelative person legallyClose => .all [
      .check "Die bezeichnete angehörige Person ist identifiziert" (!person.isEmpty && person != r.ref.donor),
      fact donorSource "Die Person ist gerade im Verhältnis zu diesem Schenker rechtlich ein naher Angehöriger" legallyClose]
  | .other => fact donorSource "Verfehlung betrifft einen vom gesetzlichen Personenkreis erfassten Menschen" .no
  | .unresolved => fact donorSource "Zielperson der Verfehlung und ihre Beziehung zum Schenker" .unknown
  | .disputed => fact donorSource "Zielperson oder Angehörigenstellung sind streitig" .disputed

structure DonorGround where
  gift : GiftRef
  donor : String
  donee : String
  actId : String
  acted : Observation
  target : MisconductTarget
  severeMisconductByDonee : Evidence := .unknown
  constitutesGrossIngratitudeByDonee : Evidence := .unknown
  reviewedAt : Moment
  donorDeathAsOfReview : Observation := .unknown
  deriving Repr

def DonorGround.qualifies (g : DonorGround) (r : Review) (gift : GiftEvidence) : Guard :=
  sameGift r g.gift donorSource (
    if !sameTime g.reviewedAt r.asOf then fact donorSource "Widerrufsgrund und Schenkerstatus für den konkreten Prüfzeitpunkt" .unknown
    else .all [
      gift.qualifies r,
      .check "Konkrete Verfehlung und genau die Parteien der Schenkung sind zugeordnet"
        (!g.actId.isEmpty && g.donor == r.ref.donor && g.donee == r.ref.donee),
      g.acted.seen r.asOf "Tatsächliche Verfehlung des Beschenkten" [donorSource],
      g.target.qualifies r,
      fact donorSource "Der bezeichnete Vorfall ist als schwere Verfehlung des Beschenkten beurteilt" g.severeMisconductByDonee,
      fact donorSource "Die bezeichnete Verfehlung begründet im konkreten Schenkungsverhältnis groben Undank"
        g.constitutesGrossIngratitudeByDonee,
      .deny (g.donorDeathAsOfReview.seen r.asOf "Der Schenker ist im betrachteten Zeitpunkt bereits gestorben" [donorSource])])

structure HeirStatus where
  gift : GiftRef
  heir : String
  donorDeath : Observation
  legallySucceededThisDonor : Evidence := .unknown
  deriving Repr

def HeirStatus.qualifies (h : HeirStatus) (r : Review) (source : String) : Guard :=
  sameGift r h.gift source (.all [
    .check "Der konkret bezeichnete Erbe ist vom Schenker unterscheidbar"
      (!h.heir.isEmpty && h.heir != r.ref.donor),
    h.donorDeath.seen r.asOf "Tatsächlicher Tod genau dieses Schenkers" [source],
    fact source "Der bezeichnete Anspruchsteller ist Erbe dieses Schenkers"
      h.legallySucceededThisDonor])

inductive HeirAct where
  | killing (actActuallyCausedDonorsDeath : Evidence)
  | obstruction (prior : DonorGround) (preventedActualExerciseOfThisRevocation : Evidence)
      (donorCouldLegallyExerciseItThen : Evidence)
  deriving Repr

def HeirAct.source : HeirAct → String
  | .killing _ => killingSource
  | .obstruction .. => obstructionSource

structure HeirGround where
  succession : HeirStatus
  actor : String
  against : String
  actId : String
  acted : Observation
  act : HeirAct
  deliberate : Evidence := .unknown
  unlawful : Evidence := .unknown
  deriving Repr

def HeirGround.operativeAct (g : HeirGround) (r : Review) (gift : GiftEvidence) : Guard :=
  match g.act with
  | .killing caused => fact killingSource "Genau die vorsätzliche und widerrechtliche Tat verursachte den Tod dieses Schenkers" caused
  | .obstruction prior prevented legallyAvailable =>
    match g.acted.when? with
    | some collision => .all [
      prior.qualifies {r with asOf := collision} gift,
      fact obstructionSource "Dem Schenker stand im Moment der Hinderung das konkrete Recht zur Ausübung offen" legallyAvailable,
      fact obstructionSource "Beschenkter verhinderte tatsächlich die Ausübung genau dieses Widerrufsrechts" prevented]
    | none => fact obstructionSource "Die vorherige Widerrufslage muss für den Zeitpunkt der konkreten Hinderung beurteilt werden" .unknown

def HeirGround.qualifies (g : HeirGround) (r : Review) (gift : GiftEvidence) : Guard :=
  let source := g.act.source
  .all [gift.qualifies r, g.succession.qualifies r source,
    .check "Die bezeichnete Tat wurde dem Beschenkten gegenüber dem Schenker zugeordnet"
      (!g.actId.isEmpty && g.actor == r.ref.donee && g.against == r.ref.donor),
    g.acted.seen r.asOf "Handlung des Beschenkten als besondere Widerrufsvoraussetzung" [source],
    compareEvents g.acted g.succession.donorDeath Moment.noLaterThan source "Tat wurde zu Lebzeiten des Schenkers ausgeübt",
    fact source "Vorsatz umfasst gerade die Tötung oder Hinderung am Widerruf" g.deliberate,
    fact source "Die konkrete Handlung geschah widerrechtlich" g.unlawful,
    g.operativeAct r gift]

inductive RevocationGround where
  | donor (record : DonorGround)
  | heir (record : HeirGround)
  deriving Repr

def RevocationGround.claimant : RevocationGround → String
  | .donor record => record.donor
  | .heir record => record.succession.heir

def RevocationGround.source : RevocationGround → String
  | .donor _ => donorSource
  | .heir record => record.act.source

def RevocationGround.applies : RevocationGround → Review → GiftEvidence → Guard
  | .donor record, r, gift => record.qualifies r gift
  | .heir record, r, gift => record.qualifies r gift

def revocationGroundRule (g : RevocationGround) (r : Review) (gift : GiftEvidence) : Branch String :=
  let guard := g.applies r gift
  let text := match g with
    | .donor _ => "Ein Widerrufsgrund wegen schwerer Verfehlung und groben Undanks ist für den Schenker gestützt."
    | .heir q => match q.act with
      | .killing _ => "Der Erbe hat nach § 530 Absatz 2 einen Widerrufsgrund wegen vorsätzlicher und widerrechtlicher Tötung."
      | .obstruction .. => "Der Erbe hat nach § 530 Absatz 2 einen Widerrufsgrund wegen vorsätzlicher und widerrechtlicher Hinderung des Schenkers."
  ⟨"gift-revocation-" ++ (match g with
    | .donor _ => "donor"
    | .heir q => match q.act with | .killing _ => "heir-killing" | .obstruction .. => "heir-obstruction"),
    [g.source],r.ref.transaction ++ " · " ++ g.claimant,text,guard,if guard.established then r.asOf.tick? else none⟩

namespace Examples

open GiftDefectLiability.Examples (day review freelyGiven)

def donor : DonorGround := {
  gift := review.ref, donor := review.ref.donor, donee := review.ref.donee,
  actId := "Verfehlung V67", acted := .occurred (day 11), target := .donor review.ref.donor,
  severeMisconductByDonee := .yes, constitutesGrossIngratitudeByDonee := .yes,
  reviewedAt := day 19, donorDeathAsOfReview := .absent }
private def relative : DonorGround := { donor with target := .closeRelative "Angehöriger K" .yes }
private def heir : HeirStatus := ⟨review.ref,"Sven",.occurred (day 17),.yes⟩
private def killing : HeirGround := ⟨heir,review.ref.donee,review.ref.donor,"Tat S4",.occurred (day 16),.killing .yes,.yes,.yes⟩
private def atObstruction : DonorGround := {donor with reviewedAt := day 13}
private def obstruction : HeirGround := {
  killing with actId := "Hinderung E19", acted := .occurred (day 13), act := .obstruction atObstruction .yes .yes }
private def openBy (g : Guard) : Bool := !g.established && !g.established false

set_option maxHeartbeats 8500000
set_option maxRecDepth 8192

theorem severeMisconductAndGrossIngratitudeRequireTheirOwnAssessment :
    (revocationGroundRule (.donor donor) review freelyGiven).supported = true ∧
    (revocationGroundRule (.donor relative) review freelyGiven).supported = true ∧
    (revocationGroundRule (.donor {donor with target := .other}) review freelyGiven).guard.established false = true ∧
    openBy (revocationGroundRule (.donor {donor with constitutesGrossIngratitudeByDonee := .unknown})
      review freelyGiven).guard = true ∧
    (revocationGroundRule (.donor {donor with donorDeathAsOfReview := heir.donorDeath})
      review freelyGiven).guard.established false = true := by decide

theorem heirsKillingGroundUsesCausationIntentUnlawfulnessAndSuccession :
    (revocationGroundRule (.heir killing) review freelyGiven).supported = true ∧
    (revocationGroundRule (.heir {killing with deliberate := .no}) review freelyGiven).guard.established false = true ∧
    (revocationGroundRule (.heir {killing with unlawful := .no}) review freelyGiven).guard.established false = true ∧
    (revocationGroundRule (.heir {killing with act := .killing .no}) review freelyGiven).guard.established false = true ∧
    openBy (revocationGroundRule (.heir {killing with succession := {heir with legallySucceededThisDonor := .unknown}})
      review freelyGiven).guard = true := by decide

theorem obstructionRequiresAnEarlierConcreteAvailabilityAndCausation :
    (revocationGroundRule (.heir obstruction) review freelyGiven).supported = true ∧
    (revocationGroundRule (.heir { obstruction with act := .obstruction atObstruction .no .yes })
      review freelyGiven).guard.established false = true ∧
    (revocationGroundRule (.heir { obstruction with act := .obstruction atObstruction .yes .no })
      review freelyGiven).guard.established false = true ∧
    openBy (revocationGroundRule (.heir { obstruction with act := .obstruction donor .yes .yes })
      review freelyGiven).guard = true := by decide

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"GW-" ++ id,description,findings,review.asOf.tick?,[],
    ["Die Auswertung beurteilt die benannten Widerrufsgründe. Erklärung, ihre Wirksamkeit und Ausschlusstatbestände haben eigene Voraussetzungen."]⟩

def cases : List PackageCase := [
  demo "GROBER-UNDANK-GEGEN-SCHENKER" "Eine tatsächlich festgestellte schwere Verfehlung gegen den Schenker begründet nach der konkreten rechtlichen Prüfung groben Undank."
    [revocationGroundRule (.donor donor) review freelyGiven],
  demo "GROBER-UNDANK-GEGEN-NAHEN-ANGEHOERIGEN" "Die schwere Verfehlung richtete sich gegen einen rechtlich eingeordneten nahen Angehörigen."
    [revocationGroundRule (.donor relative) review freelyGiven],
  demo "SCHWERE-TAT-GEGEN-FREMDEN" "Die Zielperson gehört nach konkreter Feststellung nicht zum gesetzlich bestimmten Personenkreis."
    [revocationGroundRule (.donor {donor with target := .other}) review freelyGiven],
  demo "UNDANK-OFFEN" "Das Verhalten ist als schwere Verfehlung festgestellt. Die rechtliche Beurteilung als grober Undank in der Schenkungsbeziehung ist offen."
    [revocationGroundRule (.donor {donor with constitutesGrossIngratitudeByDonee := .unknown}) review freelyGiven],
  demo "ERBE-NACH-VORSAETZLICHER-TOETUNG" "Die Tat des Beschenkten hat vorsätzlich und widerrechtlich den Tod des Schenkers verursacht. Die Erbenstellung ist geklärt."
    [revocationGroundRule (.heir killing) review freelyGiven],
  demo "TOETUNGSVORSATZ-WIDERLEGT" "Ein nicht vorsätzlicher, als solcher festgestellter Vorgang führte zum Tod."
    [revocationGroundRule (.heir {killing with deliberate := .no}) review freelyGiven],
  demo "WIDERRECHTLICHKEIT-WIDERLEGT" "Die Widerrechtlichkeit der konkreten Tötung ist widerlegt."
    [revocationGroundRule (.heir {killing with unlawful := .no}) review freelyGiven],
  demo "ERBENEIGENSCHAFT-OFFEN" "Die Tat ist belegt. Für den bezeichneten Anspruchsteller bleibt die Erbenstellung offen."
    [revocationGroundRule (.heir {killing with succession := {heir with legallySucceededThisDonor := .unknown}}) review freelyGiven],
  demo "ERBE-NACH-WIDERRUFSHINDERUNG" "Beim rechtlich offenen Widerruf des Schenkers hat der Beschenkte die Ausübung vorsätzlich und widerrechtlich verhindert."
    [revocationGroundRule (.heir obstruction) review freelyGiven],
  demo "WIDERRUFSHINDERUNG-WIDERLEGT" "Tatsächlich wurde die Ausübung des Widerrufs im bezeichneten Vorgang nicht verhindert."
    [revocationGroundRule (.heir { obstruction with act := .obstruction atObstruction .no .yes }) review freelyGiven],
  demo "RECHT-ZUM-HINDERUNGSZEITPUNKT-OFFEN" "Für die Widerrufslage liegt nur eine Beurteilung zu einem anderen Zeitpunkt vor."
    [revocationGroundRule (.heir { obstruction with act := .obstruction donor .yes .yes }) review freelyGiven]
]

end Examples

def package : Package := ⟨"gift-revocation-grounds","Widerrufsgründe des Schenkers und Erben nach § 530 BGB",Examples.cases⟩

end GermanLegalLean.BGB.GiftRevocationGrounds
