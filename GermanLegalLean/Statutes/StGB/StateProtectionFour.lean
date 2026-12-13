import GermanLegalLean.Statutes.StGB.Mitigation

namespace GermanLegalLean.StGB.StateProtectionFour

open BGB (Branch Package PackageCase)
open Mitigation (Range)

-- § 98
abbrev s98n1 := "stgb.98.1.1.1.activity-for-a-foreign-power-aimed-at-state-secrets"
abbrev s98n2 := "stgb.98.1.1.2.declaring-readiness-towards-a-foreign-power"
abbrev s98T := "stgb.98.1.1.punishment-for-treasonous-agent-activity"
abbrev s98S := "stgb.98.1.1.subsidiary-to-treason-and-obtaining-secrets"
abbrev s98sev := "stgb.98.1.2.especially-serious-case-of-agent-activity"
abbrev s98reg := "stgb.98.1.2.abuse-of-a-responsible-position-as-regular-example"
abbrev s98A2S1 := "stgb.98.2.1.mitigation-or-waiver-for-voluntary-disclosure"
abbrev s98A2S2 := "stgb.98.2.2.no-punishment-for-a-coerced-agent-who-discloses"
-- § 99
abbrev s99n1 := "stgb.99.1.1.1.intelligence-activity-for-a-foreign-service"
abbrev s99n2 := "stgb.99.1.1.2.declaring-readiness-towards-a-foreign-service"
abbrev s99T := "stgb.99.1.1.punishment-for-intelligence-agent-activity"
abbrev s99S := "stgb.99.1.1.subsidiary-to-treason-offences"
abbrev s99A2 := "stgb.99.2.1.less-serious-case-of-intelligence-activity"
abbrev s99A3 := "stgb.99.3.1.section-98-paragraph-2-applies-accordingly"
-- § 100
abbrev s100a := "stgb.100.1.1.german-with-livelihood-in-the-territory"
abbrev s100p := "stgb.100.1.1.purpose-of-bringing-about-a-war-against-the-federal-republic"
abbrev s100r := "stgb.100.1.1.relations-with-a-foreign-body"
abbrev s100T := "stgb.100.1.1.punishment-for-relations-endangering-peace"
abbrev s100sev := "stgb.100.2.1.especially-serious-case-of-relations-endangering-peace"
abbrev s100reg := "stgb.100.2.2.grave-danger-to-the-existence-as-regular-example"
abbrev s100min := "stgb.100.3.1.less-serious-case-of-relations-endangering-peace"
-- § 100a
abbrev s100aH := "stgb.100a.1.1.forged-objects-or-false-claims-knowingly"
abbrev s100aM := "stgb.100a.1.1.letting-reach-another-or-publishing"
abbrev s100aZ := "stgb.100a.1.1.purpose-of-deceiving-a-foreign-power"
abbrev s100aG := "stgb.100a.1.1.danger-of-a-serious-disadvantage"
abbrev s100aT := "stgb.100a.1.1.punishment-for-treasonous-forgery"
abbrev s100aA2 := "stgb.100a.2.1.producing-or-obtaining-forgeries-for-deception"
abbrev s100aA3 := "stgb.100a.3.1.attempt-is-punishable"
abbrev s100aA4S1 := "stgb.100a.4.1.especially-serious-case-of-treasonous-forgery"
abbrev s100aA4S2 := "stgb.100a.4.2.especially-grave-disadvantage-as-regular-example"
-- § 101
abbrev s101H := "stgb.101.1.1.intentional-offence-of-this-section-with-six-months"
abbrev s101F := "stgb.101.1.1.loss-of-public-offices-and-voting-rights"
-- § 101a
abbrev s101aH := "stgb.101a.1.1.offence-of-this-section-committed"
abbrev s101an1 := "stgb.101a.1.1.1.objects-produced-or-used-for-the-offence"
abbrev s101an2 := "stgb.101a.1.1.2.state-secrets-and-forgeries-to-which-the-offence-relates"
abbrev s101aF := "stgb.101a.1.1.confiscation-may-be-ordered"
abbrev s101aS2 := "stgb.101a.1.2.paragraph-74a-applies"
abbrev s101aS3a := "stgb.101a.1.3.confiscation-of-secrets-without-the-usual-conditions"
abbrev s101aS3b := "stgb.101a.1.3.confiscation-also-when-the-offender-acted-without-fault"
-- § 102
abbrev s102a := "stgb.102.1.1.attack-on-life-or-body-of-a-foreign-representative"
abbrev s102s := "stgb.102.1.1.victim-in-official-capacity-in-germany"
abbrev s102T := "stgb.102.1.1.punishment-for-attack-on-foreign-organs"
abbrev s102sev := "stgb.102.1.1.especially-serious-case-of-the-attack"
abbrev s102A2H := "stgb.102.2.1.imprisonment-of-six-months-for-the-attack"
abbrev s102A2F := "stgb.102.2.1.loss-of-public-offices-and-voting-rights"
-- § 104
abbrev s104flag := "stgb.104.1.1.publicly-shown-flag-of-a-foreign-state"
abbrev s104emblem := "stgb.104.1.1.sovereign-emblem-of-a-foreign-state"
abbrev s104act := "stgb.104.1.1.removing-destroying-damaging-or-defacing"
abbrev s104mis := "stgb.104.1.1.abusive-mischief-with-the-flag-or-emblem"
abbrev s104T := "stgb.104.1.1.punishment-for-violating-flags-and-emblems"
abbrev s104S2 := "stgb.104.1.2.publicly-destroying-a-flag-and-thereby-disparaging-it"
abbrev s104S3 := "stgb.104.1.3.confusingly-similar-flags-are-equal"
abbrev s104A2 := "stgb.104.2.1.attempt-is-punishable"
-- § 104a
abbrev s104aH := "stgb.104a.1.1.offences-of-this-section-prosecuted-only-on-conditions"
abbrev s104an := "stgb.104a.1.1.diplomatic-relations-with-the-other-state"
abbrev s104ar := "stgb.104a.1.1.request-for-prosecution-by-the-foreign-government"

def span (lo hi : Nat) : Range := { minMonths := lo, maxMonths := hi }
def upTo (months : Nat) : Range := { maxMonths := months, fineMaxRates := some 360 }
def lifeOr (lo hi : Nat) : String := s!"lebenslange Freiheitsstrafe oder {(span lo hi).text}"

structure Act where
  actor : String
  intent : Evidence := .unknown
  beginsDirectly : Evidence := .unknown
  especiallySevere : Evidence := .unknown
  lessSevere : Evidence := .unknown
  abuses : Evidence := .unknown
  -- §§ 98, 99
  actsForPower : Evidence := .unknown
  aimsAtSecrets : Evidence := .unknown
  declaresReady : Evidence := .unknown
  threatened94or96 : Evidence := .unknown
  givesUp : Evidence := .unknown
  discloses : Evidence := .unknown
  disclosesPromptly : Evidence := .unknown
  pressed : Evidence := .unknown
  actsForService : Evidence := .unknown
  aimsAtInfo : Evidence := .unknown
  declaresReadyService : Evidence := .unknown
  threatened94to97b : Evidence := .unknown
  -- § 100
  german : Evidence := .unknown
  livelihood : Evidence := .unknown
  warPurpose : Evidence := .unknown
  contactsBody : Evidence := .unknown
  buildsRelations : Evidence := .unknown
  gravePeril : Evidence := .unknown
  -- § 100a
  knowingly : Evidence := .unknown
  forgedObject : Evidence := .unknown
  significant : Evidence := .unknown
  passesOn : Evidence := .unknown
  toDeceive : Evidence := .unknown
  dangerHarm : Evidence := .unknown
  makesForgery : Evidence := .unknown
  toPassOn : Evidence := .unknown
  toEndanger : Evidence := .unknown
  gravestHarm : Evidence := .unknown
  -- §§ 101, 101a
  sentence6 : Evidence := .unknown
  otherOffence : Evidence := .unknown
  otherIntentional : Evidence := .unknown
  produced : Evidence := .unknown
  used : Evidence := .unknown
  destined : Evidence := .unknown
  secretObject : Evidence := .unknown
  forgedKind : Evidence := .unknown
  relatesToAct : Evidence := .unknown
  thirdParty : Evidence := .unknown
  necessary : Evidence := .unknown
  unlawfulAct : Evidence := .unknown
  withoutFault : Evidence := .unknown
  -- § 102
  attackLifeBody : Evidence := .unknown
  victimHead : Evidence := .unknown
  victimGovernment : Evidence := .unknown
  victimEnvoy : Evidence := .unknown
  officialStay : Evidence := .unknown
  -- §§ 104, 104a
  flagShown : Evidence := .unknown
  emblem : Evidence := .unknown
  removes : Evidence := .unknown
  mischief : Evidence := .unknown
  foreignFlag : Evidence := .unknown
  damagesPublicly : Evidence := .unknown
  disparages : Evidence := .unknown
  lookalike : Evidence := .unknown
  diplomatic : Evidence := .unknown
  requested : Evidence := .unknown
  deriving Repr

private def f (label : String) (e : Evidence) (src : String) : Guard := Guard.fact label e [src]

def Act.intent3 (h : Act) (s : String) : Guard := f "Vorsatz" h.intent s
def Act.severe (h : Act) (s : String) (g : Guard) : Guard :=
  .all [g, f "Besonders schwerer Fall" h.especiallySevere s]
def Act.minor (h : Act) (s : String) (g : Guard) : Guard :=
  .all [g, f "Minder schwerer Fall" h.lessSevere s]
def Act.abuse94 (h : Act) (s : String) : Guard :=
  f "Missbraucht eine verantwortliche Stellung, die ihn zur Wahrung von Staatsgeheimnissen besonders verpflichtet (§ 94 Abs. 2 Satz 2 Nr. 1)" h.abuses s

-- § 98
def Act.nr198 (h : Act) (s : String) : Guard := .all [
  f "Übt für eine fremde Macht eine Tätigkeit aus" h.actsForPower s,
  f "Die Tätigkeit ist auf die Erlangung oder Mitteilung von Staatsgeheimnissen gerichtet" h.aimsAtSecrets s]
def Act.nr298 (h : Act) (s : String) : Guard :=
  f "Erklärt sich gegenüber einer fremden Macht oder einem ihrer Mittelsmänner zu einer solchen Tätigkeit bereit" h.declaresReady s
def Act.subsidiary98 (h : Act) (s : String) : Guard :=
  .neg (f "Die Tat ist in § 94 oder § 96 Abs. 1 mit Strafe bedroht" h.threatened94or96 s)
def Act.off98 (h : Act) (s : String) : Guard :=
  .all [h.intent3 s, .any [h.nr198 s, h.nr298 s], h.subsidiary98 s]
def Act.regular98 (h : Act) (s : String) : Guard := .all [h.off98 s, h.abuse94 s]
def Act.voluntary (h : Act) (s : String) : Guard := .all [
  f "Gibt sein Verhalten freiwillig auf" h.givesUp s]
def Act.relief98 (h : Act) (s : String) (g : Guard) : Guard :=
  .all [g, h.voluntary s, f "Offenbart sein Wissen einer Dienststelle" h.discloses s]
def Act.exempt98 (h : Act) (s : String) (g : Guard) : Guard :=
  .all [g, f "Ist von der fremden Macht oder einem ihrer Mittelsmänner zu seinem Verhalten gedrängt worden" h.pressed s,
    h.voluntary s, f "Offenbart sein Wissen unverzüglich einer Dienststelle" h.disclosesPromptly s]

-- § 99
def Act.nr199 (h : Act) (s : String) : Guard := .all [
  f "Übt für den Geheimdienst einer fremden Macht eine geheimdienstliche Tätigkeit gegen die Bundesrepublik aus" h.actsForService s,
  f "Die Tätigkeit ist auf die Mitteilung oder Lieferung von Tatsachen, Gegenständen oder Erkenntnissen gerichtet" h.aimsAtInfo s]
def Act.nr299 (h : Act) (s : String) : Guard :=
  f "Erklärt sich gegenüber dem Geheimdienst einer fremden Macht oder einem seiner Mittelsmänner zu einer solchen Tätigkeit bereit" h.declaresReadyService s
def Act.subsidiary99 (h : Act) (s : String) : Guard :=
  .neg (f "Die Tat ist in § 94, § 96 Abs. 1, § 97a oder § 97b in Verbindung mit § 94 oder § 96 Abs. 1 mit Strafe bedroht" h.threatened94to97b s)
def Act.off99 (h : Act) (s : String) : Guard :=
  .all [h.intent3 s, .any [h.nr199 s, h.nr299 s], h.subsidiary99 s]

-- § 100
def Act.actor100 (h : Act) (s : String) : Guard := .all [
  f "Deutscher" h.german s,
  f "Hat seine Lebensgrundlage im räumlichen Geltungsbereich dieses Gesetzes" h.livelihood s]
def Act.purpose100 (h : Act) (s : String) : Guard :=
  f "In der Absicht, einen Krieg oder ein bewaffnetes Unternehmen gegen die Bundesrepublik herbeizuführen" h.warPurpose s
def Act.relation100 (h : Act) (s : String) : Guard := .all [
  f "Zu einer Regierung, Vereinigung oder Einrichtung außerhalb des räumlichen Geltungsbereichs oder zu einem ihrer Mittelsmänner" h.contactsBody s,
  f "Nimmt Beziehungen auf oder unterhält sie" h.buildsRelations s]
def Act.off100 (h : Act) (s : String) : Guard :=
  .all [h.intent3 s, h.actor100 s, h.purpose100 s, h.relation100 s]
def Act.regular100 (h : Act) (s : String) : Guard := .all [h.off100 s,
  f "Führt durch die Tat eine schwere Gefahr für den Bestand der Bundesrepublik herbei" h.gravePeril s]

-- § 100a
def Act.head100a (h : Act) (s : String) : Guard := .all [
  f "Handelt wider besseres Wissen" h.knowingly s,
  f "Gefälschte oder verfälschte Gegenstände, Nachrichten darüber oder unwahre Behauptungen tatsächlicher Art" h.forgedObject s,
  f "Im Falle der Echtheit oder Wahrheit für die äußere Sicherheit oder die Beziehungen zu einer fremden Macht von Bedeutung" h.significant s]
def Act.passes100a (h : Act) (s : String) : Guard :=
  f "Lässt es an einen anderen gelangen oder macht es öffentlich bekannt" h.passesOn s
def Act.deceive100a (h : Act) (s : String) : Guard :=
  f "Um einer fremden Macht vorzutäuschen, dass es sich um echte Gegenstände oder um Tatsachen handele" h.toDeceive s
def Act.danger100a (h : Act) (s : String) : Guard :=
  f "Führt dadurch die Gefahr eines schweren Nachteils für die äußere Sicherheit oder die Beziehungen zu einer fremden Macht herbei" h.dangerHarm s
def Act.off100aA1 (h : Act) (s : String) : Guard :=
  .all [h.intent3 s, h.head100a s, h.passes100a s, h.deceive100a s, h.danger100a s]
def Act.make100a (h : Act) (s : String) : Guard :=
  f "Stellt Gegenstände durch Fälschung oder Verfälschung her oder verschafft sie sich" h.makesForgery s
def Act.off100aA2 (h : Act) (s : String) : Guard := .all [h.intent3 s, h.make100a s,
  f "Um sie zur Täuschung einer fremden Macht an einen anderen gelangen zu lassen oder öffentlich bekanntzumachen" h.toPassOn s,
  f "Um dadurch die Gefahr eines schweren Nachteils herbeizuführen" h.toEndanger s]
def Act.off100a (h : Act) (s : String) : Guard := .any [h.off100aA1 s, h.off100aA2 s]
def Act.attempt100a (h : Act) (s : String) : Guard := .all [h.intent3 s,
  f "Setzt unmittelbar zur Tat an" h.beginsDirectly s,
  .any [.all [h.head100a s, h.deceive100a s],
    .all [h.make100a s, f "Um sie zur Täuschung einer fremden Macht an einen anderen gelangen zu lassen oder öffentlich bekanntzumachen" h.toPassOn s]]]
def Act.regular100a (h : Act) (s : String) : Guard := .all [h.off100a s,
  f "Führt durch die Tat einen besonders schweren Nachteil herbei" h.gravestHarm s]

-- §§ 101, 101a
def Act.section2 (h : Act) (s : String) : Guard := .any [h.off98 s, h.off99 s, h.off100 s, h.off100a s,
  f "Straftat nach den §§ 94 bis 97b" h.otherOffence s]
def Act.section2Intent (h : Act) (s : String) : Guard := .any [h.off98 s, h.off99 s, h.off100 s, h.off100a s,
  f "Vorsätzliche Straftat nach den §§ 94 bis 97b" h.otherIntentional s]
def Act.side101 (h : Act) (s : String) : Guard := .all [h.section2Intent s,
  f "Freiheitsstrafe von mindestens sechs Monaten" h.sentence6 s]
def Act.nr1101a (h : Act) (s : String) : Guard := .any [
  f "Durch die Tat hervorgebracht" h.produced s,
  f "Zur Begehung oder Vorbereitung der Tat gebraucht" h.used s,
  f "Zur Begehung oder Vorbereitung der Tat bestimmt gewesen" h.destined s]
def Act.nr2101a (h : Act) (s : String) : Guard := .all [.any [
  f "Gegenstand, der ein Staatsgeheimnis ist" h.secretObject s,
  f "Gegenstand der in § 100a bezeichneten Art" h.forgedKind s],
  f "Die Tat bezieht sich auf den Gegenstand" h.relatesToAct s]
def Act.seize101a (h : Act) (s : String) : Guard := .all [h.section2 s, .any [h.nr1101a s, h.nr2101a s]]
def Act.third101a (h : Act) (s : String) : Guard := .all [h.seize101a s,
  f "Einziehung betrifft einen Gegenstand eines Dritten (§ 74a)" h.thirdParty s]
def Act.force101a (h : Act) (s : String) : Guard := .all [h.section2 s, h.nr2101a s,
  f "Einziehung ist erforderlich, um die Gefahr eines schweren Nachteils für die äußere Sicherheit abzuwenden" h.necessary s]
def Act.forceNoFault101a (h : Act) (s : String) : Guard := .all [
  f "Rechtswidrige Tat nach diesem Abschnitt" h.unlawfulAct s,
  f "Der Täter handelte ohne Schuld" h.withoutFault s, h.nr2101a s,
  f "Einziehung ist erforderlich, um die Gefahr eines schweren Nachteils für die äußere Sicherheit abzuwenden" h.necessary s]

-- § 102
def Act.att102 (h : Act) (s : String) : Guard := .all [
  f "Angriff auf Leib oder Leben" h.attackLifeBody s, .any [
    f "Angegriffener ist ein ausländisches Staatsoberhaupt" h.victimHead s,
    f "Angegriffener ist Mitglied einer ausländischen Regierung" h.victimGovernment s,
    f "Angegriffener ist im Bundesgebiet beglaubigter Leiter einer ausländischen diplomatischen Vertretung" h.victimEnvoy s]]
def Act.stay102 (h : Act) (s : String) : Guard :=
  f "Der Angegriffene hält sich in amtlicher Eigenschaft im Inland auf" h.officialStay s
def Act.off102 (h : Act) (s : String) : Guard := .all [h.intent3 s, h.att102 s, h.stay102 s]
def Act.side102 (h : Act) (s : String) : Guard := .all [h.off102 s,
  f "Freiheitsstrafe von mindestens sechs Monaten" h.sentence6 s]

-- § 104
def Act.flag104 (h : Act) (s : String) : Guard :=
  f "Auf Grund von Rechtsvorschriften oder nach anerkanntem Brauch öffentlich gezeigte Flagge eines ausländischen Staates" h.flagShown s
def Act.emblem104 (h : Act) (s : String) : Guard :=
  f "Hoheitszeichen eines ausländischen Staates, von einer anerkannten Vertretung öffentlich angebracht" h.emblem s
def Act.act104 (h : Act) (s : String) : Guard :=
  f "Entfernt, zerstört, beschädigt oder macht unkenntlich" h.removes s
def Act.mis104 (h : Act) (s : String) : Guard :=
  f "Verübt beschimpfenden Unfug daran" h.mischief s
def Act.off104S1 (h : Act) (s : String) : Guard :=
  .all [h.intent3 s, .any [h.flag104 s, h.emblem104 s], .any [h.act104 s, h.mis104 s]]
def Act.flagS3 (h : Act) (s : String) : Guard :=
  f "Der Flagge zum Verwechseln ähnliche Flagge" h.lookalike s
def Act.flag104S2 (h : Act) (s : String) : Guard :=
  .any [f "Flagge eines ausländischen Staates" h.foreignFlag s, h.flagS3 s]
def Act.off104S2 (h : Act) (s : String) : Guard := .all [h.intent3 s, h.flag104S2 s,
  f "Zerstört oder beschädigt die Flagge öffentlich" h.damagesPublicly s,
  f "Verunglimpft sie dadurch" h.disparages s]
def Act.attempt104 (h : Act) (s : String) : Guard := .all [h.intent3 s,
  f "Setzt unmittelbar zur Tat an" h.beginsDirectly s,
  .any [.all [.any [h.flag104 s, h.emblem104 s], .any [h.act104 s, h.mis104 s]],
    .all [h.flag104S2 s, f "Zerstört oder beschädigt die Flagge öffentlich" h.damagesPublicly s]]]

-- § 104a
def Act.section3 (h : Act) (s : String) : Guard := .any [h.off102 s, h.off104S1 s, h.off104S2 s]
def Act.dip104a (h : Act) (s : String) : Guard :=
  f "Die Bundesrepublik unterhält zu dem anderen Staat diplomatische Beziehungen" h.diplomatic s
def Act.req104a (h : Act) (s : String) : Guard :=
  f "Ein Strafverlangen der ausländischen Regierung liegt vor" h.requested s
def Act.prosecutable104a (h : Act) (s : String) : Guard :=
  .all [h.section3 s, h.dip104a s, h.req104a s]

def Act.findings (h : Act) : List (Branch String) :=
  let b := fun (id src : String) (out : String) (g : Guard) => (⟨id, [src], h.actor, out, g, none⟩ : Branch String)
  let t := fun (name : String) (r : Range) => s!"{name}: {r.text}"
  let tl := fun (name : String) (txt : String) => s!"{name}: {txt}"
  [b "stgb-98-1-1" s98n1 "Tätigkeit für eine fremde Macht, gerichtet auf Staatsgeheimnisse" (h.nr198 s98n1),
   b "stgb-98-1-2" s98n2 "Bereiterklärung gegenüber einer fremden Macht" (h.nr298 s98n2),
   b "stgb-98-1-t" s98T (t "Landesverräterische Agententätigkeit" (upTo 60)) (h.off98 s98T),
   b "stgb-98-1-s" s98S "Die Tat ist nicht in § 94 oder § 96 Abs. 1 mit Strafe bedroht" (h.subsidiary98 s98S),
   b "stgb-98-1-sev" s98sev (t "Besonders schwerer Fall der Agententätigkeit" (span 12 120)) (h.severe s98sev (h.off98 s98sev)),
   b "stgb-98-1-reg" s98reg "Regelmäßig ein besonders schwerer Fall: Missbrauch einer verantwortlichen Stellung" (h.regular98 s98reg),
   b "stgb-98-2-1" s98A2S1
     (tl "Milderung oder Absehen von Strafe möglich" s!"{(Mitigation.discretionary (upTo 60)).text} oder Absehen von Strafe")
     (h.relief98 s98A2S1 (h.off98 s98A2S1)),
   b "stgb-98-2-2" s98A2S2 "Nicht nach dieser Vorschrift zu bestrafen" (h.exempt98 s98A2S2 (h.off98 s98A2S2)),
   b "stgb-99-1-1" s99n1 "Geheimdienstliche Tätigkeit für den Geheimdienst einer fremden Macht" (h.nr199 s99n1),
   b "stgb-99-1-2" s99n2 "Bereiterklärung gegenüber dem Geheimdienst einer fremden Macht" (h.nr299 s99n2),
   b "stgb-99-1-t" s99T (t "Geheimdienstliche Agententätigkeit" (span 6 120)) (h.off99 s99T),
   b "stgb-99-1-s" s99S "Die Tat ist nicht nach den §§ 94 bis 97b mit Strafe bedroht" (h.subsidiary99 s99S),
   b "stgb-99-2" s99A2 (t "Minder schwerer Fall der geheimdienstlichen Agententätigkeit" (upTo 60)) (h.minor s99A2 (h.off99 s99A2)),
   b "stgb-99-3-relief" s99A3
     (tl "Milderung oder Absehen von Strafe möglich" s!"{(Mitigation.discretionary (span 6 120)).text} oder Absehen von Strafe")
     (h.relief98 s99A3 (h.off99 s99A3)),
   b "stgb-99-3-exempt" s99A3 "Nicht nach dieser Vorschrift zu bestrafen" (h.exempt98 s99A3 (h.off99 s99A3)),
   b "stgb-100-1-a" s100a "Deutscher mit Lebensgrundlage im Geltungsbereich" (h.actor100 s100a),
   b "stgb-100-1-p" s100p "Absicht, einen Krieg oder ein bewaffnetes Unternehmen herbeizuführen" (h.purpose100 s100p),
   b "stgb-100-1-r" s100r "Beziehungen zu einer ausländischen Regierung, Vereinigung oder Einrichtung" (h.relation100 s100r),
   b "stgb-100-1-t" s100T (t "Friedensgefährdende Beziehungen" (span 12 180)) (h.off100 s100T),
   b "stgb-100-2-1" s100sev (tl "Besonders schwerer Fall friedensgefährdender Beziehungen" (lifeOr 60 180)) (h.severe s100sev (h.off100 s100sev)),
   b "stgb-100-2-2" s100reg "Regelmäßig ein besonders schwerer Fall: schwere Gefahr für den Bestand" (h.regular100 s100reg),
   b "stgb-100-3" s100min (t "Minder schwerer Fall friedensgefährdender Beziehungen" (span 12 60)) (h.minor s100min (h.off100 s100min)),
   b "stgb-100a-1-h" s100aH "Wissentlich gefälschte Gegenstände oder unwahre Behauptungen von Bedeutung" (h.head100a s100aH),
   b "stgb-100a-1-m" s100aM "Gelangenlassen oder öffentliches Bekanntmachen" (h.passes100a s100aM),
   b "stgb-100a-1-z" s100aZ "Absicht, eine fremde Macht zu täuschen" (h.deceive100a s100aZ),
   b "stgb-100a-1-g" s100aG "Gefahr eines schweren Nachteils" (h.danger100a s100aG),
   b "stgb-100a-1-t" s100aT (t "Landesverräterische Fälschung" (span 6 60)) (h.off100aA1 s100aT),
   b "stgb-100a-2" s100aA2 (t "Herstellen oder Verschaffen von Fälschungen zur Täuschung" (span 6 60)) (h.off100aA2 s100aA2),
   b "stgb-100a-3" s100aA3 "Versuch ist strafbar" (h.attempt100a s100aA3),
   b "stgb-100a-4-1" s100aA4S1 (t "Besonders schwerer Fall der landesverräterischen Fälschung" (span 12 180)) (h.severe s100aA4S1 (h.off100a s100aA4S1)),
   b "stgb-100a-4-2" s100aA4S2 "Regelmäßig ein besonders schwerer Fall: besonders schwerer Nachteil" (h.regular100a s100aA4S2),
   b "stgb-101-h" s101H "Voraussetzungen der Nebenfolgen liegen vor" (h.side101 s101H),
   b "stgb-101-f" s101F "Aberkennung der Amtsfähigkeit, der Wählbarkeit und des Stimmrechts (§ 45 Abs. 2 und 5) möglich" (h.side101 s101F),
   b "stgb-101a-h" s101aH "Straftat nach diesem Abschnitt begangen" (h.section2 s101aH),
   b "stgb-101a-1" s101an1 "Tatprodukte, Tatmittel und Tatobjekte der Nummer 1" (h.nr1101a s101an1),
   b "stgb-101a-2" s101an2 "Staatsgeheimnisse und Fälschungen, auf die sich die Tat bezieht" (h.nr2101a s101an2),
   b "stgb-101a-f" s101aF "Einziehung möglich" (h.seize101a s101aF),
   b "stgb-101a-s2" s101aS2 "Einziehung auch bei einem Dritten nach § 74a möglich" (h.third101a s101aS2),
   b "stgb-101a-s3a" s101aS3a "Einziehung auch ohne die Voraussetzungen des § 74 Abs. 3 Satz 1 und des § 74b" (h.force101a s101aS3a),
   b "stgb-101a-s3b" s101aS3b "Einziehung auch bei Handeln ohne Schuld" (h.forceNoFault101a s101aS3b),
   b "stgb-102-1-a" s102a "Angriff auf Leib oder Leben eines ausländischen Staatsorgans oder Vertreters" (h.att102 s102a),
   b "stgb-102-1-s" s102s "Aufenthalt in amtlicher Eigenschaft im Inland" (h.stay102 s102s),
   b "stgb-102-1-t" s102T (t "Angriff gegen Organe und Vertreter ausländischer Staaten" (upTo 60)) (h.off102 s102T),
   b "stgb-102-1-sev" s102sev (t "Besonders schwerer Fall des Angriffs" (span 12 180)) (h.severe s102sev (h.off102 s102sev)),
   b "stgb-102-2-h" s102A2H "Voraussetzungen der Nebenfolgen liegen vor" (h.side102 s102A2H),
   b "stgb-102-2-f" s102A2F "Aberkennung der Amtsfähigkeit, der Wählbarkeit und des Stimmrechts (§ 45 Abs. 2 und 5) möglich" (h.side102 s102A2F),
   b "stgb-104-1-flag" s104flag "Öffentlich gezeigte Flagge eines ausländischen Staates" (h.flag104 s104flag),
   b "stgb-104-1-emblem" s104emblem "Öffentlich angebrachtes Hoheitszeichen eines ausländischen Staates" (h.emblem104 s104emblem),
   b "stgb-104-1-act" s104act "Entfernen, Zerstören, Beschädigen oder Unkenntlichmachen" (h.act104 s104act),
   b "stgb-104-1-mis" s104mis "Beschimpfender Unfug an Flagge oder Hoheitszeichen" (h.mis104 s104mis),
   b "stgb-104-1-t" s104T (t "Verletzung von Flaggen und Hoheitszeichen ausländischer Staaten" (upTo 24)) (h.off104S1 s104T),
   b "stgb-104-1-2" s104S2 (t "Öffentliches Zerstören oder Beschädigen einer Flagge mit Verunglimpfung" (upTo 24)) (h.off104S2 s104S2),
   b "stgb-104-1-3" s104S3 "Zum Verwechseln ähnliche Flagge steht der Flagge gleich" (h.flagS3 s104S3),
   b "stgb-104-2" s104A2 "Versuch ist strafbar" (h.attempt104 s104A2),
   b "stgb-104a-h" s104aH "Verfolgung der Straftat nach diesem Abschnitt zulässig" (h.prosecutable104a s104aH),
   b "stgb-104a-n" s104an "Diplomatische Beziehungen zum anderen Staat" (h.dip104a s104an),
   b "stgb-104a-r" s104ar "Strafverlangen der ausländischen Regierung" (h.req104a s104ar)]

namespace Examples

def base : Act := { actor := "Anna Meier" }
def agent : Act := { base with intent := .yes, actsForPower := .yes, aimsAtSecrets := .yes, threatened94or96 := .no }
def promise : Act := { base with intent := .yes, declaresReady := .yes, threatened94or96 := .no }
def regret : Act := { agent with givesUp := .yes, discloses := .yes }
def coerced : Act := { agent with pressed := .yes, givesUp := .yes, disclosesPromptly := .yes }
def spy : Act := { base with intent := .yes, actsForService := .yes, aimsAtInfo := .yes, threatened94to97b := .no }
def spyReady : Act := { base with intent := .yes, declaresReadyService := .yes, threatened94to97b := .no }
def spyRegret : Act := { spy with givesUp := .yes, discloses := .yes }
def spyCoerced : Act := { spy with pressed := .yes, givesUp := .yes, disclosesPromptly := .yes }
def war : Act := { base with intent := .yes, german := .yes, livelihood := .yes, warPurpose := .yes,
                             contactsBody := .yes, buildsRelations := .yes }
def forgery : Act := { base with intent := .yes, knowingly := .yes, forgedObject := .yes, significant := .yes,
                                 passesOn := .yes, toDeceive := .yes, dangerHarm := .yes }
def making : Act := { base with intent := .yes, makesForgery := .yes, toPassOn := .yes, toEndanger := .yes }
def sentenced : Act := { agent with sentence6 := .yes }
def seizure : Act := { agent with used := .yes }
def attack : Act := { base with intent := .yes, attackLifeBody := .yes, victimHead := .yes, officialStay := .yes }
def flagAct : Act := { base with intent := .yes, flagShown := .yes, removes := .yes }
def burning : Act := { base with intent := .yes, foreignFlag := .yes, damagesPublicly := .yes, disparages := .yes }
def prosecution : Act := { attack with diplomatic := .yes, requested := .yes }

theorem agents_need_intent_activity_aim_and_no_graver_offence :
    (agent.off98 s98T).established ∧
    (promise.off98 s98T).established ∧
    (({ agent with intent := .no } : Act).off98 s98T).established == false ∧
    (({ agent with actsForPower := .no } : Act).off98 s98T).established == false ∧
    (({ agent with aimsAtSecrets := .no } : Act).off98 s98T).established == false ∧
    (({ agent with threatened94or96 := .yes } : Act).off98 s98T).established == false ∧
    (({ agent with threatened94or96 := .unknown } : Act).off98 s98T).established == false ∧
    (({ agent with intent := .unknown } : Act).off98 s98T).established == false ∧
    (({ agent with abuses := .yes } : Act).regular98 s98reg).established ∧
    (agent.regular98 s98reg).established == false ∧
    (({ agent with especiallySevere := .yes } : Act).severe s98sev (agent.off98 s98sev)).established ∧
    (agent.severe s98sev (agent.off98 s98sev)).established == false ∧
    (regret.relief98 s98A2S1 (regret.off98 s98A2S1)).established ∧
    (({ regret with discloses := .no } : Act).relief98 s98A2S1 (regret.off98 s98A2S1)).established == false ∧
    (({ regret with givesUp := .unknown } : Act).relief98 s98A2S1 (regret.off98 s98A2S1)).established == false ∧
    (coerced.exempt98 s98A2S2 (coerced.off98 s98A2S2)).established ∧
    (({ coerced with pressed := .no } : Act).exempt98 s98A2S2 (coerced.off98 s98A2S2)).established == false ∧
    (({ coerced with disclosesPromptly := .no } : Act).exempt98 s98A2S2 (coerced.off98 s98A2S2)).established == false ∧
    (({ coerced with givesUp := .no } : Act).exempt98 s98A2S2 (coerced.off98 s98A2S2)).established == false ∧
    (spy.off99 s99T).established ∧
    (spyReady.off99 s99T).established ∧
    (({ spy with actsForService := .no } : Act).off99 s99T).established == false ∧
    (({ spy with aimsAtInfo := .no } : Act).off99 s99T).established == false ∧
    (({ spy with threatened94to97b := .yes } : Act).off99 s99T).established == false ∧
    (({ spy with lessSevere := .yes } : Act).minor s99A2 (spy.off99 s99A2)).established ∧
    (spy.minor s99A2 (spy.off99 s99A2)).established == false ∧
    (spyRegret.relief98 s99A3 (spyRegret.off99 s99A3)).established ∧
    (spyCoerced.exempt98 s99A3 (spyCoerced.off99 s99A3)).established ∧
    (({ spyCoerced with pressed := .no } : Act).exempt98 s99A3 (spyCoerced.off99 s99A3)).established == false := by
  decide +kernel

theorem relations_endangering_peace_need_german_livelihood_purpose_and_relations :
    (war.off100 s100T).established ∧
    (({ war with german := .no } : Act).off100 s100T).established == false ∧
    (({ war with livelihood := .no } : Act).off100 s100T).established == false ∧
    (({ war with warPurpose := .no } : Act).off100 s100T).established == false ∧
    (({ war with contactsBody := .no } : Act).off100 s100T).established == false ∧
    (({ war with buildsRelations := .no } : Act).off100 s100T).established == false ∧
    (({ war with intent := .unknown } : Act).off100 s100T).established == false ∧
    (({ war with especiallySevere := .yes } : Act).severe s100sev (war.off100 s100sev)).established ∧
    (war.severe s100sev (war.off100 s100sev)).established == false ∧
    (({ war with gravePeril := .yes } : Act).regular100 s100reg).established ∧
    (({ war with german := .no, gravePeril := .yes } : Act).regular100 s100reg).established == false ∧
    (({ war with lessSevere := .yes } : Act).minor s100min (war.off100 s100min)).established ∧
    (war.minor s100min (war.off100 s100min)).established == false := by
  decide +kernel

theorem treasonous_forgery_needs_knowledge_deception_and_danger :
    (forgery.off100aA1 s100aT).established ∧
    (({ forgery with knowingly := .no } : Act).off100aA1 s100aT).established == false ∧
    (({ forgery with forgedObject := .no } : Act).off100aA1 s100aT).established == false ∧
    (({ forgery with significant := .no } : Act).off100aA1 s100aT).established == false ∧
    (({ forgery with passesOn := .no } : Act).off100aA1 s100aT).established == false ∧
    (({ forgery with toDeceive := .no } : Act).off100aA1 s100aT).established == false ∧
    (({ forgery with dangerHarm := .no } : Act).off100aA1 s100aT).established == false ∧
    (({ forgery with dangerHarm := .unknown } : Act).off100aA1 s100aT).established == false ∧
    (making.off100aA2 s100aA2).established ∧
    (({ making with makesForgery := .no } : Act).off100aA2 s100aA2).established == false ∧
    (({ making with toPassOn := .no } : Act).off100aA2 s100aA2).established == false ∧
    (({ making with toEndanger := .no } : Act).off100aA2 s100aA2).established == false ∧
    (({ forgery with dangerHarm := .no, beginsDirectly := .yes } : Act).attempt100a s100aA3).established ∧
    (forgery.attempt100a s100aA3).established == false ∧
    (({ making with toPassOn := .no, beginsDirectly := .yes } : Act).attempt100a s100aA3).established == false ∧
    (({ forgery with especiallySevere := .yes } : Act).severe s100aA4S1 (forgery.off100a s100aA4S1)).established ∧
    (forgery.severe s100aA4S1 (forgery.off100a s100aA4S1)).established == false ∧
    (({ making with gravestHarm := .yes } : Act).regular100a s100aA4S2).established ∧
    (({ making with gravestHarm := .yes, makesForgery := .no } : Act).regular100a s100aA4S2).established == false := by
  decide +kernel

theorem consequences_and_attacks_need_offence_sentence_and_the_object_link :
    (sentenced.side101 s101H).established ∧
    (({ sentenced with sentence6 := .no } : Act).side101 s101H).established == false ∧
    (({ sentenced with intent := .no } : Act).side101 s101H).established == false ∧
    (({ base with otherIntentional := .yes, sentence6 := .yes } : Act).side101 s101H).established ∧
    (({ base with otherOffence := .yes, sentence6 := .yes } : Act).side101 s101H).established == false ∧
    (seizure.seize101a s101aF).established ∧
    (({ seizure with used := .no, secretObject := .yes, relatesToAct := .yes } : Act).seize101a s101aF).established ∧
    (({ seizure with used := .no, secretObject := .yes } : Act).seize101a s101aF).established == false ∧
    (({ seizure with thirdParty := .yes } : Act).third101a s101aS2).established ∧
    (seizure.third101a s101aS2).established == false ∧
    (({ agent with forgedKind := .yes, relatesToAct := .yes, necessary := .yes } : Act).force101a s101aS3a).established ∧
    (({ agent with forgedKind := .yes, relatesToAct := .yes } : Act).force101a s101aS3a).established == false ∧
    (({ unlawfulAct := .yes, withoutFault := .yes, secretObject := .yes, relatesToAct := .yes, necessary := .yes,
        actor := "Anna Meier" } : Act).forceNoFault101a s101aS3b).established ∧
    (({ unlawfulAct := .yes, withoutFault := .no, secretObject := .yes, relatesToAct := .yes, necessary := .yes,
        actor := "Anna Meier" } : Act).forceNoFault101a s101aS3b).established == false ∧
    (attack.off102 s102T).established ∧
    (({ attack with victimHead := .no, victimEnvoy := .yes } : Act).off102 s102T).established ∧
    (({ attack with victimHead := .no } : Act).off102 s102T).established == false ∧
    (({ attack with attackLifeBody := .no } : Act).off102 s102T).established == false ∧
    (({ attack with officialStay := .no } : Act).off102 s102T).established == false ∧
    (({ attack with intent := .unknown } : Act).off102 s102T).established == false ∧
    (({ attack with sentence6 := .yes } : Act).side102 s102A2H).established ∧
    (attack.side102 s102A2H).established == false := by
  decide +kernel

theorem flag_offences_and_prosecution_need_every_element :
    (flagAct.off104S1 s104T).established ∧
    (({ flagAct with flagShown := .no, emblem := .yes } : Act).off104S1 s104T).established ∧
    (({ flagAct with flagShown := .no } : Act).off104S1 s104T).established == false ∧
    (({ flagAct with removes := .no, mischief := .yes } : Act).off104S1 s104T).established ∧
    (({ flagAct with removes := .no } : Act).off104S1 s104T).established == false ∧
    (({ flagAct with intent := .no } : Act).off104S1 s104T).established == false ∧
    (burning.off104S2 s104S2).established ∧
    (({ burning with foreignFlag := .no, lookalike := .yes } : Act).off104S2 s104S2).established ∧
    (({ burning with foreignFlag := .no } : Act).off104S2 s104S2).established == false ∧
    (({ burning with damagesPublicly := .no } : Act).off104S2 s104S2).established == false ∧
    (({ burning with disparages := .no } : Act).off104S2 s104S2).established == false ∧
    (({ flagAct with beginsDirectly := .yes, removes := .no } : Act).attempt104 s104A2).established == false ∧
    (({ flagAct with beginsDirectly := .yes } : Act).attempt104 s104A2).established ∧
    (prosecution.prosecutable104a s104aH).established ∧
    (({ prosecution with diplomatic := .no } : Act).prosecutable104a s104aH).established == false ∧
    (({ prosecution with requested := .no } : Act).prosecutable104a s104aH).established == false ∧
    (({ prosecution with requested := .unknown } : Act).prosecutable104a s104aH).established == false ∧
    (({ prosecution with attackLifeBody := .no } : Act).prosecutable104a s104aH).established == false ∧
    (({ burning with diplomatic := .yes, requested := .yes } : Act).prosecutable104a s104aH).established := by
  decide +kernel

private def demo (id description : String) (h : Act) : PackageCase :=
  ⟨"stgb-" ++ id, description, h.findings, none, [],
    ["Vorsatz, Tätigkeit für eine fremde Macht oder deren Geheimdienst, Bereiterklärung, Strafbarkeit nach den §§ 94 bis 97b, Freiwilligkeit, Offenbarung und Drängen, besonders schwere und minder schwere Fälle, Absicht, Gefahr und Nachteil, Person und Aufenthalt des Angegriffenen, Verunglimpfung, verhängte Strafe, Gegenstandsbezug, Erforderlichkeit der Einziehung sowie diplomatische Beziehungen und Strafverlangen sind festgestellt."]⟩

def cases : List PackageCase := [
  demo "98-agent" "Der Täter übt für eine fremde Macht eine auf Staatsgeheimnisse gerichtete Tätigkeit aus." agent,
  demo "98-ready" "Der Täter erklärt sich gegenüber einem Mittelsmann der fremden Macht zu dieser Tätigkeit bereit." promise,
  demo "98-no-aim" "Die Tätigkeit ist nicht auf Staatsgeheimnisse gerichtet." { agent with aimsAtSecrets := .no },
  demo "98-no-intent" "Der Täter handelt nicht vorsätzlich." { agent with intent := .no },
  demo "98-treason" "Die Tat ist bereits nach § 94 oder § 96 Abs. 1 mit Strafe bedroht." { agent with threatened94or96 := .yes },
  demo "98-severe" "Die Agententätigkeit ist ein besonders schwerer Fall." { agent with especiallySevere := .yes },
  demo "98-abuse" "Der Täter missbraucht seine verantwortliche Stellung als Geheimnisträger." { agent with abuses := .yes },
  demo "98-regret" "Der Täter gibt sein Verhalten freiwillig auf und offenbart sein Wissen einer Dienststelle." regret,
  demo "98-silent" "Der Täter gibt auf, offenbart sein Wissen aber nicht." { regret with discloses := .no },
  demo "98-coerced" "Die fremde Macht hat den Täter gedrängt; er gibt auf und offenbart unverzüglich." coerced,
  demo "98-not-coerced" "Der Täter wurde nicht gedrängt." { coerced with pressed := .no },
  demo "98-late" "Der Täter offenbart sein Wissen nicht unverzüglich." { coerced with disclosesPromptly := .no },
  demo "99-spy" "Der Täter übt für den Geheimdienst einer fremden Macht eine geheimdienstliche Tätigkeit aus." spy,
  demo "99-ready" "Der Täter erklärt sich gegenüber dem Geheimdienst einer fremden Macht bereit." spyReady,
  demo "99-no-service" "Die Tätigkeit erfolgt nicht für einen Geheimdienst." { spy with actsForService := .no },
  demo "99-no-aim" "Die Tätigkeit ist nicht auf Mitteilung oder Lieferung gerichtet." { spy with aimsAtInfo := .no },
  demo "99-treason" "Die Tat ist bereits nach § 94 mit Strafe bedroht." { spy with threatened94to97b := .yes },
  demo "99-minor" "Der Fall ist minder schwer." { spy with lessSevere := .yes },
  demo "99-regret" "Der Täter gibt auf und offenbart sein Wissen einer Dienststelle." spyRegret,
  demo "99-coerced" "Der Geheimdienst hat den Täter gedrängt; er gibt auf und offenbart unverzüglich." spyCoerced,
  demo "99-not-coerced" "Der Täter wurde nicht gedrängt." { spyCoerced with pressed := .no },
  demo "100-war" "Ein Deutscher mit Lebensgrundlage im Inland unterhält zu einer ausländischen Regierung Beziehungen, um einen Krieg herbeizuführen." war,
  demo "100-not-german" "Der Täter ist kein Deutscher." { war with german := .no },
  demo "100-abroad" "Der Täter hat seine Lebensgrundlage nicht im Inland." { war with livelihood := .no },
  demo "100-no-purpose" "Dem Täter fehlt die Kriegsabsicht." { war with warPurpose := .no },
  demo "100-no-contact" "Der Täter kontaktiert keine Stelle außerhalb des Geltungsbereichs." { war with contactsBody := .no },
  demo "100-no-relations" "Es kommt zu keinen Beziehungen." { war with buildsRelations := .no },
  demo "100-severe" "Die Tat ist ein besonders schwerer Fall." { war with especiallySevere := .yes },
  demo "100-peril" "Die Tat führt eine schwere Gefahr für den Bestand der Bundesrepublik herbei." { war with gravePeril := .yes },
  demo "100-minor" "Der Fall ist minder schwer." { war with lessSevere := .yes },
  demo "100a-forgery" "Der Täter lässt wider besseres Wissen gefälschte Unterlagen an einen anderen gelangen, um eine fremde Macht zu täuschen." forgery,
  demo "100a-honest" "Der Täter kennt die Fälschung nicht." { forgery with knowingly := .no },
  demo "100a-genuine" "Die Gegenstände sind echt." { forgery with forgedObject := .no },
  demo "100a-trivial" "Die Gegenstände wären auch im Falle der Echtheit ohne Bedeutung." { forgery with significant := .no },
  demo "100a-no-passing" "Der Täter gibt die Gegenstände nicht weiter." { forgery with passesOn := .no },
  demo "100a-no-deception" "Der Täter will keine fremde Macht täuschen." { forgery with toDeceive := .no },
  demo "100a-no-danger" "Es entsteht keine Gefahr eines schweren Nachteils." { forgery with dangerHarm := .no },
  demo "100a-making" "Der Täter fälscht Gegenstände, um sie einer fremden Macht unterzuschieben und dadurch zu gefährden." making,
  demo "100a-no-aim" "Der Täter will die Fälschung nicht weitergeben." { making with toPassOn := .no },
  demo "100a-no-forging" "Der Täter fälscht und beschafft nichts." { making with makesForgery := .no },
  demo "100a-attempt" "Der Täter setzt zur Weitergabe an; die Gefahr tritt nicht ein." { forgery with dangerHarm := .no, beginsDirectly := .yes },
  demo "100a-severe" "Die Fälschung ist ein besonders schwerer Fall." { forgery with especiallySevere := .yes },
  demo "100a-gravest" "Die Tat bringt einen besonders schweren Nachteil." { making with gravestHarm := .yes },
  demo "101-side" "Der Täter wird wegen geheimdienstlicher Agententätigkeit zu acht Monaten verurteilt." { spy with sentence6 := .yes },
  demo "101-short" "Die Freiheitsstrafe beträgt weniger als sechs Monate." { agent with sentence6 := .no },
  demo "101-other" "Verurteilt wird wegen einer vorsätzlichen Tat nach § 94." { base with otherIntentional := .yes, sentence6 := .yes },
  demo "101-negligent" "Verurteilt wird wegen einer nicht vorsätzlichen Tat nach § 97." { base with otherOffence := .yes, sentence6 := .yes },
  demo "101a-used" "Der Gegenstand diente zur Begehung der Tat." seizure,
  demo "101a-produced" "Der Gegenstand ist durch die Tat hervorgebracht worden." { agent with produced := .yes },
  demo "101a-destined" "Der Gegenstand war zur Vorbereitung der Tat bestimmt." { agent with destined := .yes },
  demo "101a-secret" "Der Gegenstand ist ein Staatsgeheimnis, auf das sich die Tat bezieht." { agent with secretObject := .yes, relatesToAct := .yes },
  demo "101a-forged" "Der Gegenstand ist eine Fälschung nach § 100a, auf die sich die Tat bezieht." { forgery with forgedKind := .yes, relatesToAct := .yes },
  demo "101a-no-link" "Der Gegenstand ist ein Staatsgeheimnis, auf das sich die Tat nicht bezieht." { agent with secretObject := .yes, relatesToAct := .no },
  demo "101a-third" "Der Gegenstand gehört einem Dritten." { seizure with thirdParty := .yes },
  demo "101a-necessary" "Die Einziehung des Staatsgeheimnisses ist zur Abwehr eines schweren Nachteils erforderlich." { agent with secretObject := .yes, relatesToAct := .yes, necessary := .yes },
  demo "101a-not-necessary" "Die Einziehung ist nicht erforderlich." { agent with secretObject := .yes, relatesToAct := .yes, necessary := .no },
  demo "101a-no-fault" "Der Täter handelte ohne Schuld; die Einziehung ist erforderlich." { base with unlawfulAct := .yes, withoutFault := .yes, secretObject := .yes, relatesToAct := .yes, necessary := .yes },
  demo "101a-culpable" "Der Täter handelte schuldhaft." { base with unlawfulAct := .yes, withoutFault := .no, secretObject := .yes, relatesToAct := .yes, necessary := .yes },
  demo "101a-no-offence" "Es liegt keine Straftat dieses Abschnitts vor." { seizure with intent := .no },
  demo "102-head" "Der Täter greift ein ausländisches Staatsoberhaupt an, das sich amtlich im Inland aufhält." attack,
  demo "102-government" "Der Täter greift ein Mitglied einer ausländischen Regierung an." { attack with victimHead := .no, victimGovernment := .yes },
  demo "102-envoy" "Der Täter greift den beglaubigten Leiter einer ausländischen Vertretung an." { attack with victimHead := .no, victimEnvoy := .yes },
  demo "102-private" "Das Opfer gehört keinem der geschützten Personenkreise an." { attack with victimHead := .no },
  demo "102-no-attack" "Es liegt kein Angriff auf Leib oder Leben vor." { attack with attackLifeBody := .no },
  demo "102-private-stay" "Der Angegriffene hält sich nicht in amtlicher Eigenschaft im Inland auf." { attack with officialStay := .no },
  demo "102-severe" "Der Angriff ist ein besonders schwerer Fall." { attack with especiallySevere := .yes },
  demo "102-side" "Der Täter wird zu sieben Monaten Freiheitsstrafe verurteilt." { attack with sentence6 := .yes },
  demo "102-short" "Die Freiheitsstrafe beträgt weniger als sechs Monate." { attack with sentence6 := .no },
  demo "104-flag" "Der Täter entfernt eine öffentlich gezeigte Flagge eines ausländischen Staates." flagAct,
  demo "104-emblem" "Der Täter beschädigt das Hoheitszeichen einer ausländischen Vertretung." { flagAct with flagShown := .no, emblem := .yes },
  demo "104-mischief" "Der Täter verübt beschimpfenden Unfug an der Flagge." { flagAct with removes := .no, mischief := .yes },
  demo "104-no-object" "Die Flagge wird nicht öffentlich gezeigt und ist kein Hoheitszeichen." { flagAct with flagShown := .no },
  demo "104-no-act" "Der Täter lässt die Flagge unberührt." { flagAct with removes := .no },
  demo "104-no-intent" "Der Täter handelt nicht vorsätzlich." { flagAct with intent := .no },
  demo "104-burning" "Der Täter verbrennt öffentlich eine ausländische Flagge und verunglimpft sie dadurch." burning,
  demo "104-lookalike" "Die verbrannte Flagge ist einer ausländischen Flagge zum Verwechseln ähnlich." { burning with foreignFlag := .no, lookalike := .yes },
  demo "104-not-flag" "Der Gegenstand ist keine ausländische Flagge." { burning with foreignFlag := .no },
  demo "104-private" "Die Flagge wird nicht öffentlich beschädigt." { burning with damagesPublicly := .no },
  demo "104-no-disparagement" "Die Beschädigung verunglimpft die Flagge nicht." { burning with disparages := .no },
  demo "104-attempt" "Der Täter setzt zum Entfernen der Flagge an." { flagAct with beginsDirectly := .yes },
  demo "104a-prosecutable" "Es bestehen diplomatische Beziehungen und die ausländische Regierung verlangt die Strafverfolgung." prosecution,
  demo "104a-no-relations" "Es bestehen keine diplomatischen Beziehungen." { prosecution with diplomatic := .no },
  demo "104a-no-request" "Die ausländische Regierung hat kein Strafverlangen gestellt." { prosecution with requested := .no },
  demo "104a-no-offence" "Es liegt keine Straftat dieses Abschnitts vor." { prosecution with attackLifeBody := .no },
  demo "104a-flag" "Die Flaggenverletzung wird auf Strafverlangen verfolgt." { flagAct with diplomatic := .yes, requested := .yes }
]

end Examples

def package : Package := ⟨"state-protection-four",
  "Landesverräterische und geheimdienstliche Agententätigkeit, friedensgefährdende Beziehungen, Nebenfolgen und Straftaten gegen ausländische Staaten nach §§ 98 bis 104a StGB",
  Examples.cases⟩

end GermanLegalLean.StGB.StateProtectionFour
