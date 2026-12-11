import GermanLegalLean.Statutes.StGB.Mitigation

namespace GermanLegalLean.StGB.PublicOrderThree

open BGB (Branch Package PackageCase)
open Mitigation (Range)

-- § 132a
abbrev s132aH := "stgb.132a.1.1.unauthorised-use-of-designations-or-uniforms"
abbrev s132an1 := "stgb.132a.1.1.1.titles-degrees-and-public-dignities"
abbrev s132an2 := "stgb.132a.1.1.2.listed-professional-titles"
abbrev s132an3 := "stgb.132a.1.1.3.publicly-appointed-expert"
abbrev s132an4 := "stgb.132a.1.1.4.uniforms-official-dress-and-insignia"
abbrev s132aT := "stgb.132a.1.1.punishment-for-misuse-of-titles"
abbrev s132aA2 := "stgb.132a.2.1.confusingly-similar-designations-are-equal"
abbrev s132aA3 := "stgb.132a.3.1.churches-and-religious-societies"
abbrev s132aA4 := "stgb.132a.4.1.confiscation-of-uniforms-and-insignia"
-- § 133
abbrev s133A1o := "stgb.133.1.1.things-in-official-custody"
abbrev s133A1c := "stgb.133.1.1.destroying-damaging-or-withdrawing"
abbrev s133A1t := "stgb.133.1.1.punishment-for-breach-of-official-custody"
abbrev s133A2 := "stgb.133.2.1.custody-of-a-church-or-religious-society"
abbrev s133A3 := "stgb.133.3.1.qualified-for-entrusted-things"
-- § 134
abbrev s134k := "stgb.134.1.knowledge"
abbrev s134o := "stgb.134.1.official-document-posted-for-announcement"
abbrev s134c := "stgb.134.1.destroying-removing-or-defacing"
abbrev s134t := "stgb.134.1.punishment-for-violating-official-notices"
-- § 136
abbrev s136A1o := "stgb.136.1.1.object-seized-or-attached"
abbrev s136A1c := "stgb.136.1.1.destroying-damaging-or-withdrawing-from-seizure"
abbrev s136A1t := "stgb.136.1.1.punishment-for-breach-of-seizure"
abbrev s136A2s := "stgb.136.2.1.breaking-an-official-seal"
abbrev s136A2c := "stgb.136.2.1.voiding-the-closure-of-a-seal"
abbrev s136A2t := "stgb.136.2.1.same-punishment-for-seal-breach"
abbrev s136A3a := "stgb.136.3.1.no-offence-without-a-lawful-official-act"
abbrev s136A3b := "stgb.136.3.2.mistaken-belief-in-lawfulness-is-irrelevant"
abbrev s136A4 := "stgb.136.4.1.section-113-paragraph-4-applies-accordingly"
-- § 140
abbrev s140H := "stgb.140.1.listed-offences"
abbrev s140n1 := "stgb.140.1.1.rewarding-after-commission-or-attempt"
abbrev s140n2 := "stgb.140.1.2.approving-in-a-manner-suitable-to-disturb-the-peace"
abbrev s140T := "stgb.140.1.punishment-for-rewarding-or-approving-offences"
-- § 145
abbrev s145A1H := "stgb.145.1.1.intentionally-or-knowingly-abusing-emergency-calls"
abbrev s145A1n1 := "stgb.145.1.1.1.abusing-emergency-calls-or-signals"
abbrev s145A1n2 := "stgb.145.1.1.2.feigning-the-need-for-help"
abbrev s145A1T := "stgb.145.1.1.punishment-for-abuse-of-emergency-calls"
abbrev s145A2H := "stgb.145.2.1.intentionally-or-knowingly-impairing-safety-means"
abbrev s145A2n1 := "stgb.145.2.1.1.removing-or-defacing-warning-signs"
abbrev s145A2n2 := "stgb.145.2.1.2.removing-or-disabling-protective-devices"
abbrev s145A2T := "stgb.145.2.1.punishment-unless-damage-offence"
-- § 145a
abbrev s145aE := "stgb.145a.1.violating-a-supervision-instruction-and-endangering-the-purpose"
abbrev s145aT := "stgb.145a.1.punishment-for-violating-supervision-instructions"
abbrev s145aS2 := "stgb.145a.2.application-by-the-supervisory-authority"
-- § 145c
abbrev s145cA := "stgb.145c.1.practising-a-profession-or-trade"
abbrev s145cB := "stgb.145c.1.having-another-practise-it-for-oneself"
abbrev s145cC := "stgb.145c.1.prohibited-by-a-criminal-court"
abbrev s145cT := "stgb.145c.1.punishment-for-breach-of-a-professional-ban"

def upTo (months : Nat) : Range := { maxMonths := months, fineMaxRates := some 360 }

structure Act where
  actor : String
  intent : Evidence := .yes
  knowing : Evidence := .yes
  -- § 132a
  unauthorised : Evidence := .no
  usesTitle : Evidence := .no
  usesProfession : Evidence := .no
  usesExpert : Evidence := .no
  wearsUniform : Evidence := .no
  similarDesignation : Evidence := .no
  similarUniform : Evidence := .no
  churchDesignation : Evidence := .no
  churchUniform : Evidence := .no
  -- §§ 133, 134, 136
  inCustody : Evidence := .no
  churchCustody : Evidence := .no
  entrusted : Evidence := .no
  damagesObject : Evidence := .no
  withdrawsObject : Evidence := .no
  officialNotice : Evidence := .no
  defacesNotice : Evidence := .no
  seizedObject : Evidence := .no
  officialSeal : Evidence := .no
  sealDamaged : Evidence := .no
  sealVoided : Evidence := .no
  unlawfulOfficialAct : Evidence := .no
  assumesLawful : Evidence := .no
  errUnlawful : Evidence := .no
  errAvoidable : Evidence := .no
  remedyReasonable : Evidence := .no
  -- § 140
  listedOffence : Evidence := .no
  childAbuseOffence : Evidence := .no
  rewards : Evidence := .no
  offenceCommitted : Evidence := .no
  approves : Evidence := .no
  suitablePeace : Evidence := .no
  publicForm : Evidence := .no
  -- §§ 145, 145a, 145c
  abusesEmergency : Evidence := .no
  feignsNeed : Evidence := .no
  removesWarning : Evidence := .no
  tampersProtection : Evidence := .no
  damageOffence : Evidence := .no
  underSupervision : Evidence := .no
  violatesInstruction : Evidence := .no
  endangersPurpose : Evidence := .no
  applicationFiled : Evidence := .no
  practises : Evidence := .no
  letsPractise : Evidence := .no
  bannedByCourt : Evidence := .no
  deriving Repr

private def f (label : String) (e : Evidence) (src : String) : Guard := Guard.fact label e [src]

def Act.intent3 (h : Act) (s : String) : Guard := f "Vorsatz" h.intent s

-- § 132a
def Act.core132a (h : Act) (s : String) : Guard := .all [h.intent3 s, f "Unbefugt" h.unauthorised s]
def Act.title132a (h : Act) (s : String) : Guard :=
  f "Führt inländische oder ausländische Amts- oder Dienstbezeichnungen, akademische Grade, Titel oder öffentliche Würden" h.usesTitle s
def Act.profession132a (h : Act) (s : String) : Guard :=
  f "Führt eine der aufgeführten Berufsbezeichnungen" h.usesProfession s
def Act.expert132a (h : Act) (s : String) : Guard :=
  f "Führt die Bezeichnung öffentlich bestellter Sachverständiger" h.usesExpert s
def Act.uniform132a (h : Act) (s : String) : Guard :=
  f "Trägt inländische oder ausländische Uniformen, Amtskleidungen oder Amtsabzeichen" h.wearsUniform s
def Act.conduct132a (h : Act) (s : String) : Guard :=
  .any [h.title132a s, h.profession132a s, h.expert132a s, h.uniform132a s]
def Act.offence132a (h : Act) : Guard := .all [h.core132a s132aT, h.conduct132a s132aT]
def Act.similar132a (h : Act) (s : String) : Guard := .any [
  f "Zum Verwechseln ähnliche Bezeichnung, ähnlicher akademischer Grad, Titel oder ähnliche Würde" h.similarDesignation s,
  f "Zum Verwechseln ähnliche Uniform, Amtskleidung oder ähnliches Amtsabzeichen" h.similarUniform s]
def Act.equal132a (h : Act) : Guard := .all [h.core132a s132aA2, h.similar132a s132aA2]
def Act.church132a (h : Act) (s : String) : Guard := .any [
  f "Führt Amtsbezeichnung, Titel oder Würde einer Kirche oder anderen Religionsgesellschaft des öffentlichen Rechts" h.churchDesignation s,
  f "Trägt Amtskleidung oder Amtsabzeichen einer Kirche oder anderen Religionsgesellschaft des öffentlichen Rechts" h.churchUniform s]
def Act.churchOffence132a (h : Act) : Guard := .all [h.core132a s132aA3, h.church132a s132aA3]
def Act.confiscate132a (h : Act) : Guard := .all [h.core132a s132aA4,
  .any [h.uniform132a s132aA4, f "Zum Verwechseln ähnliche Uniform, Amtskleidung oder ähnliches Amtsabzeichen" h.similarUniform s132aA4,
    f "Trägt Amtskleidung oder Amtsabzeichen einer Kirche oder anderen Religionsgesellschaft des öffentlichen Rechts" h.churchUniform s132aA4]]

-- § 133
def Act.object133 (h : Act) (s : String) : Guard :=
  f "Schriftstücke oder andere bewegliche Sachen in dienstlicher Verwahrung oder dienstlich in Verwahrung gegeben" h.inCustody s
def Act.churchObject133 (h : Act) (s : String) : Guard :=
  f "Schriftstücke oder andere bewegliche Sachen in amtlicher Verwahrung einer Kirche oder anderen Religionsgesellschaft des öffentlichen Rechts" h.churchCustody s
def Act.conduct133 (h : Act) (s : String) : Guard := .any [
  f "Zerstört, beschädigt oder macht unbrauchbar" h.damagesObject s,
  f "Entzieht der dienstlichen Verfügung" h.withdrawsObject s]
def Act.offence133a1 (h : Act) : Guard := .all [h.intent3 s133A1t, h.object133 s133A1t, h.conduct133 s133A1t]
def Act.offence133a2 (h : Act) : Guard := .all [h.intent3 s133A2, h.churchObject133 s133A2, h.conduct133 s133A2]
def Act.offence133a3 (h : Act) : Guard := .all [h.intent3 s133A3, .any [h.object133 s133A3, h.churchObject133 s133A3],
  h.conduct133 s133A3,
  f "Sache dem Täter als Amtsträger oder für den öffentlichen Dienst besonders Verpflichteten anvertraut oder zugänglich geworden" h.entrusted s133A3]

-- § 134
def Act.knowing134 (h : Act) (s : String) : Guard := f "Wissentlich" h.knowing s
def Act.object134 (h : Act) (s : String) : Guard :=
  f "Dienstliches Schriftstück, das zur Bekanntmachung öffentlich angeschlagen oder ausgelegt ist" h.officialNotice s
def Act.conduct134 (h : Act) (s : String) : Guard :=
  f "Zerstört, beseitigt, verunstaltet, macht unkenntlich oder entstellt in seinem Sinn" h.defacesNotice s
def Act.offence134 (h : Act) : Guard := .all [h.knowing134 s134t, h.object134 s134t, h.conduct134 s134t]

-- § 136
def Act.object136 (h : Act) (s : String) : Guard :=
  f "Sache, die gepfändet oder sonst dienstlich in Beschlag genommen ist" h.seizedObject s
def Act.conduct136 (h : Act) (s : String) : Guard := .any [
  f "Zerstört, beschädigt oder macht unbrauchbar" h.damagesObject s,
  f "Entzieht ganz oder zum Teil der Verstrickung" h.withdrawsObject s]
def Act.seal136 (h : Act) (s : String) : Guard :=
  f "Dienstliches Siegel, angelegt um Sachen in Beschlag zu nehmen, dienstlich zu verschließen oder zu bezeichnen" h.officialSeal s
def Act.sealDamage136 (h : Act) (s : String) : Guard := f "Beschädigt, löst ab oder macht das Siegel unkenntlich" h.sealDamaged s
def Act.sealVoid136 (h : Act) (s : String) : Guard := f "Macht den durch das Siegel bewirkten Verschluss ganz oder zum Teil unwirksam" h.sealVoided s
def Act.base1136 (h : Act) (s : String) : Guard := .all [h.intent3 s, h.object136 s, h.conduct136 s]
def Act.base2136 (h : Act) (s : String) : Guard := .all [h.intent3 s, h.seal136 s, .any [h.sealDamage136 s, h.sealVoid136 s]]
def Act.core136 (h : Act) (s : String) : Guard := .any [h.base1136 s, h.base2136 s]
def Act.unlawful136 (h : Act) (s : String) : Guard :=
  f "Pfändung, Beschlagnahme oder Anlegung des Siegels nicht durch eine rechtmäßige Diensthandlung" h.unlawfulOfficialAct s
def Act.errUnlawful136 (h : Act) (s : String) : Guard :=
  f "Täter nimmt irrig an, die Diensthandlung sei nicht rechtmäßig" h.errUnlawful s
def Act.avoidable136 (h : Act) (s : String) : Guard := f "Irrtum war vermeidbar" h.errAvoidable s
def Act.remedy136 (h : Act) (s : String) : Guard :=
  f "Es war zuzumuten, sich mit Rechtsbehelfen gegen die vermeintlich rechtswidrige Diensthandlung zu wehren" h.remedyReasonable s
def Act.excused136 (h : Act) (s : String) : Guard :=
  .all [h.errUnlawful136 s, .neg (h.avoidable136 s), .neg (h.remedy136 s)]
def Act.punishable136 (h : Act) (s : String) : Guard := .all [.neg (h.unlawful136 s), .neg (h.excused136 s)]
def Act.offence136a1 (h : Act) : Guard := .all [h.base1136 s136A1t, h.punishable136 s136A1t]
def Act.offence136a2 (h : Act) : Guard := .all [h.base2136 s136A2t, h.punishable136 s136A2t]
def Act.seal136a2 (h : Act) : Guard := .all [h.intent3 s136A2s, h.seal136 s136A2s, h.sealDamage136 s136A2s]
def Act.void136a2 (h : Act) : Guard := .all [h.intent3 s136A2c, h.seal136 s136A2c, h.sealVoid136 s136A2c]
def Act.noLawfulAct136 (h : Act) : Guard := .all [h.core136 s136A3a, h.unlawful136 s136A3a]
def Act.mistakenLawful136 (h : Act) : Guard := .all [h.core136 s136A3b, h.unlawful136 s136A3b,
  f "Täter nimmt irrig an, die Diensthandlung sei rechtmäßig" h.assumesLawful s136A3b]
def Act.mitigate136 (h : Act) : Guard := .all [h.core136 s136A4, .neg (h.unlawful136 s136A4),
  h.errUnlawful136 s136A4, h.avoidable136 s136A4]
def Act.noPunishment136 (h : Act) : Guard := .all [h.core136 s136A4, .neg (h.unlawful136 s136A4), h.excused136 s136A4]
def Act.mitigateRemedy136 (h : Act) : Guard := .all [h.core136 s136A4, .neg (h.unlawful136 s136A4),
  h.errUnlawful136 s136A4, .neg (h.avoidable136 s136A4), h.remedy136 s136A4]

-- § 140
def Act.catalogue140 (h : Act) (s : String) : Guard := .any [
  f "Rechtswidrige Tat nach § 138 Abs. 1 Nr. 2 bis 4 und 5 letzte Alternative oder § 126 Abs. 1" h.listedOffence s,
  f "Rechtswidrige Tat nach § 176 Abs. 1, § 176c oder § 176d" h.childAbuseOffence s]
def Act.reward140 (h : Act) (s : String) : Guard := .all [
  f "Belohnt die Tat" h.rewards s, f "Tat ist begangen oder in strafbarer Weise versucht worden" h.offenceCommitted s]
def Act.approve140 (h : Act) (s : String) : Guard := .all [
  f "Billigt die Tat" h.approves s,
  f "Eignung zur Störung des öffentlichen Friedens" h.suitablePeace s,
  f "Öffentlich, in einer Versammlung oder durch Verbreiten eines Inhalts" h.publicForm s]
def Act.offence140 (h : Act) : Guard := .all [h.intent3 s140T, h.catalogue140 s140T,
  .any [h.reward140 s140T, h.approve140 s140T]]

-- § 145
def Act.knowing145 (h : Act) (s : String) : Guard := f "Absicht oder Wissentlichkeit" h.knowing s
def Act.abuse145 (h : Act) (s : String) : Guard := f "Mißbraucht Notrufe oder Notzeichen" h.abusesEmergency s
def Act.feign145 (h : Act) (s : String) : Guard :=
  f "Täuscht vor, wegen eines Unglücksfalles, gemeiner Gefahr oder Not sei Hilfe erforderlich" h.feignsNeed s
def Act.offence145a1 (h : Act) : Guard := .all [h.knowing145 s145A1T, .any [h.abuse145 s145A1T, h.feign145 s145A1T]]
def Act.warning145 (h : Act) (s : String) : Guard :=
  f "Beseitigt, macht unkenntlich oder entstellt Warn- oder Verbotszeichen" h.removesWarning s
def Act.protection145 (h : Act) (s : String) : Guard :=
  f "Beseitigt, verändert oder macht Schutzvorrichtungen oder Rettungsgeräte unbrauchbar" h.tampersProtection s
def Act.offence145a2 (h : Act) : Guard := .all [h.knowing145 s145A2T, .any [h.warning145 s145A2T, h.protection145 s145A2T],
  .neg (f "Tat in § 303 oder § 304 mit Strafe bedroht" h.damageOffence s145A2T)]

-- § 145a
def Act.violation145a (h : Act) (s : String) : Guard := .all [h.intent3 s,
  f "Während der Führungsaufsicht" h.underSupervision s,
  f "Verstoß gegen eine bestimmte Weisung der in § 68b Abs. 1 bezeichneten Art" h.violatesInstruction s,
  f "Zweck der Maßregel gefährdet" h.endangersPurpose s]
def Act.offence145a (h : Act) : Guard := h.violation145a s145aT
def Act.prosecutable145a (h : Act) : Guard := .all [h.violation145a s145aS2,
  f "Antrag der Aufsichtsstelle (§ 68a)" h.applicationFiled s145aS2]

-- § 145c
def Act.practise145c (h : Act) (s : String) : Guard :=
  f "Übt Beruf, Berufszweig, Gewerbe oder Gewerbezweig für sich oder einen anderen aus" h.practises s
def Act.letPractise145c (h : Act) (s : String) : Guard :=
  f "Lässt Beruf, Berufszweig, Gewerbe oder Gewerbezweig durch einen anderen für sich ausüben" h.letsPractise s
def Act.banned145c (h : Act) (s : String) : Guard :=
  f "Dem Täter oder dem anderen ist die Ausübung strafgerichtlich untersagt" h.bannedByCourt s
def Act.offence145c (h : Act) : Guard := .all [h.intent3 s145cT,
  .any [h.practise145c s145cT, h.letPractise145c s145cT], h.banned145c s145cT]

def Act.findings (h : Act) : List (Branch String) :=
  let b := fun (id src : String) (out : String) (g : Guard) => (⟨id, [src], h.actor, out, g, none⟩ : Branch String)
  let t := fun (name : String) (r : Range) => s!"{name}: {r.text}"
  [b "stgb-132a-1-h" s132aH "Unbefugtes Führen oder Tragen" (h.core132a s132aH),
   b "stgb-132a-1-1" s132an1 "Amts- oder Dienstbezeichnung, akademischer Grad, Titel oder Würde" (h.title132a s132an1),
   b "stgb-132a-1-2" s132an2 "Aufgeführte Berufsbezeichnung" (h.profession132a s132an2),
   b "stgb-132a-1-3" s132an3 "Bezeichnung öffentlich bestellter Sachverständiger" (h.expert132a s132an3),
   b "stgb-132a-1-4" s132an4 "Uniform, Amtskleidung oder Amtsabzeichen" (h.uniform132a s132an4),
   b "stgb-132a-1-t" s132aT (t "Missbrauch von Titeln, Berufsbezeichnungen und Abzeichen" (upTo 12)) h.offence132a,
   b "stgb-132a-2" s132aA2 "Zum Verwechseln ähnliche Zeichen stehen gleich" h.equal132a,
   b "stgb-132a-3" s132aA3 "Zeichen der Kirchen und Religionsgesellschaften des öffentlichen Rechts" h.churchOffence132a,
   b "stgb-132a-4" s132aA4 "Einziehung der Gegenstände nach Absatz 1 Nummer 4 möglich" h.confiscate132a,
   b "stgb-133-1-o" s133A1o "Sache in dienstlicher Verwahrung" (h.object133 s133A1o),
   b "stgb-133-1-c" s133A1c "Zerstören, Beschädigen, Unbrauchbarmachen oder der Verfügung Entziehen" (h.conduct133 s133A1c),
   b "stgb-133-1-t" s133A1t (t "Verwahrungsbruch" (upTo 24)) h.offence133a1,
   b "stgb-133-2" s133A2 (t "Verwahrungsbruch bei kirchlicher Verwahrung" (upTo 24)) h.offence133a2,
   b "stgb-133-3" s133A3 (t "Verwahrungsbruch an anvertrauten Sachen" (upTo 60)) h.offence133a3,
   b "stgb-134-k" s134k "Wissentliches Handeln" (h.knowing134 s134k),
   b "stgb-134-o" s134o "Öffentlich angeschlagenes oder ausgelegtes dienstliches Schriftstück" (h.object134 s134o),
   b "stgb-134-c" s134c "Zerstören, Beseitigen, Verunstalten, Unkenntlichmachen oder Entstellen" (h.conduct134 s134c),
   b "stgb-134-t" s134t (t "Verletzung amtlicher Bekanntmachungen" (upTo 12)) h.offence134,
   b "stgb-136-1-o" s136A1o "Gepfändete oder beschlagnahmte Sache" (h.object136 s136A1o),
   b "stgb-136-1-c" s136A1c "Zerstören, Beschädigen, Unbrauchbarmachen oder der Verstrickung Entziehen" (h.conduct136 s136A1c),
   b "stgb-136-1-t" s136A1t (t "Verstrickungsbruch" (upTo 12)) h.offence136a1,
   b "stgb-136-2-s" s136A2s "Beschädigen, Ablösen oder Unkenntlichmachen eines dienstlichen Siegels" h.seal136a2,
   b "stgb-136-2-c" s136A2c "Unwirksammachen des durch ein Siegel bewirkten Verschlusses" h.void136a2,
   b "stgb-136-2-t" s136A2t (t "Siegelbruch" (upTo 12)) h.offence136a2,
   b "stgb-136-3-a" s136A3a "Keine Strafbarkeit ohne rechtmäßige Diensthandlung" h.noLawfulAct136,
   b "stgb-136-3-b" s136A3b "Irrige Annahme der Rechtmäßigkeit ändert daran nichts" h.mistakenLawful136,
   b "stgb-136-4-a" s136A4 "Milderung oder Absehen von Strafe bei vermeidbarem Irrtum über die Rechtswidrigkeit möglich" h.mitigate136,
   b "stgb-136-4-b" s136A4 "Keine Strafbarkeit bei unvermeidbarem Irrtum und unzumutbarem Rechtsbehelf" h.noPunishment136,
   b "stgb-136-4-c" s136A4 "Milderung oder Absehen von Strafe bei unvermeidbarem Irrtum und zumutbarem Rechtsbehelf möglich" h.mitigateRemedy136,
   b "stgb-140-h" s140H "Rechtswidrige Tat des Katalogs" (h.catalogue140 s140H),
   b "stgb-140-1" s140n1 "Belohnen nach Begehung oder strafbarem Versuch" (h.reward140 s140n1),
   b "stgb-140-2" s140n2 "Öffentliches Billigen in einer zur Friedensstörung geeigneten Weise" (h.approve140 s140n2),
   b "stgb-140-t" s140T (t "Belohnung und Billigung von Straftaten" (upTo 36)) h.offence140,
   b "stgb-145-1-h" s145A1H "Absicht oder Wissentlichkeit" (h.knowing145 s145A1H),
   b "stgb-145-1-1" s145A1n1 "Missbrauch von Notrufen oder Notzeichen" (h.abuse145 s145A1n1),
   b "stgb-145-1-2" s145A1n2 "Vortäuschen einer Hilfsbedürftigkeit" (h.feign145 s145A1n2),
   b "stgb-145-1-t" s145A1T (t "Missbrauch von Notrufen" (upTo 12)) h.offence145a1,
   b "stgb-145-2-h" s145A2H "Absicht oder Wissentlichkeit" (h.knowing145 s145A2H),
   b "stgb-145-2-1" s145A2n1 "Beseitigen von Warn- oder Verbotszeichen" (h.warning145 s145A2n1),
   b "stgb-145-2-2" s145A2n2 "Beseitigen oder Unbrauchbarmachen von Schutzvorrichtungen oder Rettungsgeräten" (h.protection145 s145A2n2),
   b "stgb-145-2-t" s145A2T (t "Beeinträchtigung von Unfallverhütungs- und Nothilfemitteln" (upTo 24)) h.offence145a2,
   b "stgb-145a-e" s145aE "Weisungsverstoß während der Führungsaufsicht mit Gefährdung des Maßregelzwecks" (h.violation145a s145aE),
   b "stgb-145a-t" s145aT (t "Verstoß gegen Weisungen während der Führungsaufsicht" (upTo 36)) h.offence145a,
   b "stgb-145a-2" s145aS2 "Verfolgung nur auf Antrag der Aufsichtsstelle" h.prosecutable145a,
   b "stgb-145c-a" s145cA "Ausüben eines Berufs oder Gewerbes" (h.practise145c s145cA),
   b "stgb-145c-b" s145cB "Ausübenlassen durch einen anderen" (h.letPractise145c s145cB),
   b "stgb-145c-c" s145cC "Strafgerichtliche Untersagung" (h.banned145c s145cC),
   b "stgb-145c-t" s145cT (t "Verstoß gegen das Berufsverbot" (upTo 12)) h.offence145c]

namespace Examples

def title : Act := { actor := "Anna Meier", unauthorised := .yes, usesTitle := .yes }
def custody : Act := { actor := "Bernd Kohl", inCustody := .yes, damagesObject := .yes }
def notice : Act := { actor := "Carla Voss", officialNotice := .yes, defacesNotice := .yes }
def seizure : Act := { actor := "Dirk Wolf", seizedObject := .yes, withdrawsObject := .yes }
def stamp : Act := { actor := "Eva Lang", officialSeal := .yes, sealDamaged := .yes }
def reward : Act := { actor := "Finn Ruf", listedOffence := .yes, rewards := .yes, offenceCommitted := .yes }
def approval : Act := { actor := "Gisela Roth", listedOffence := .yes, approves := .yes, suitablePeace := .yes, publicForm := .yes }
def alarm : Act := { actor := "Hugo Berg", abusesEmergency := .yes }
def hazard : Act := { actor := "Ida Lenz", removesWarning := .yes }
def breach : Act := { actor := "Jan Krug", underSupervision := .yes, violatesInstruction := .yes, endangersPurpose := .yes }
def ban : Act := { actor := "Kira Dahl", practises := .yes, bannedByCourt := .yes }

theorem titles_and_uniforms_need_unauthorised_conduct_and_a_covered_designation :
    title.offence132a.established ∧
    ({ title with usesTitle := .no, usesProfession := .yes } : Act).offence132a.established ∧
    ({ title with usesTitle := .no, usesExpert := .yes } : Act).offence132a.established ∧
    ({ title with usesTitle := .no, wearsUniform := .yes } : Act).offence132a.established ∧
    ({ title with usesTitle := .no, similarDesignation := .yes } : Act).equal132a.established ∧
    ({ title with usesTitle := .no, churchUniform := .yes } : Act).churchOffence132a.established ∧
    ({ title with usesTitle := .no, similarUniform := .yes } : Act).confiscate132a.established ∧
    (({ title with unauthorised := .no } : Act).offence132a).established false ∧
    (({ title with usesTitle := .no } : Act).offence132a).established false ∧
    (({ title with intent := .no } : Act).offence132a).established false ∧
    (({ title with usesTitle := .no, similarDesignation := .yes } : Act).offence132a).established false ∧
    (({ title with usesTitle := .no, similarDesignation := .yes, unauthorised := .no } : Act).equal132a).established false ∧
    title.churchOffence132a.established false ∧
    title.confiscate132a.established false := by
  decide +kernel

theorem custody_and_notice_breaches_need_the_protected_object_and_the_conduct :
    custody.offence133a1.established ∧
    ({ custody with damagesObject := .no, withdrawsObject := .yes } : Act).offence133a1.established ∧
    ({ custody with inCustody := .no, churchCustody := .yes } : Act).offence133a2.established ∧
    ({ custody with entrusted := .yes } : Act).offence133a3.established ∧
    notice.offence134.established ∧
    (({ custody with inCustody := .no } : Act).offence133a1).established false ∧
    (({ custody with damagesObject := .no } : Act).offence133a1).established false ∧
    (({ custody with intent := .no } : Act).offence133a1).established false ∧
    custody.offence133a3.established false ∧
    custody.offence133a2.established false ∧
    (({ notice with knowing := .no } : Act).offence134).established false ∧
    (({ notice with officialNotice := .no } : Act).offence134).established false ∧
    (({ notice with defacesNotice := .no } : Act).offence134).established false := by
  decide +kernel

theorem seizure_and_seal_breach_need_a_lawful_official_act_and_no_excused_error :
    seizure.offence136a1.established ∧ stamp.offence136a2.established ∧
    ({ stamp with sealDamaged := .no, sealVoided := .yes } : Act).void136a2.established ∧
    ({ seizure with unlawfulOfficialAct := .yes } : Act).noLawfulAct136.established ∧
    ({ seizure with unlawfulOfficialAct := .yes, assumesLawful := .yes } : Act).mistakenLawful136.established ∧
    ({ seizure with errUnlawful := .yes, errAvoidable := .yes } : Act).mitigate136.established ∧
    ({ seizure with errUnlawful := .yes, errAvoidable := .yes } : Act).offence136a1.established ∧
    ({ seizure with errUnlawful := .yes } : Act).noPunishment136.established ∧
    ({ seizure with errUnlawful := .yes, remedyReasonable := .yes } : Act).mitigateRemedy136.established ∧
    (({ seizure with seizedObject := .no } : Act).offence136a1).established false ∧
    (({ seizure with withdrawsObject := .no } : Act).offence136a1).established false ∧
    (({ seizure with unlawfulOfficialAct := .yes } : Act).offence136a1).established false ∧
    (({ seizure with errUnlawful := .yes } : Act).offence136a1).established false ∧
    (({ stamp with officialSeal := .no } : Act).offence136a2).established false ∧
    seizure.noLawfulAct136.established false ∧
    seizure.mitigate136.established false := by
  decide +kernel

theorem rewarding_approving_and_emergency_offences_need_each_element :
    reward.offence140.established ∧ approval.offence140.established ∧
    ({ approval with listedOffence := .no, childAbuseOffence := .yes } : Act).offence140.established ∧
    alarm.offence145a1.established ∧ ({ alarm with abusesEmergency := .no, feignsNeed := .yes } : Act).offence145a1.established ∧
    hazard.offence145a2.established ∧ ({ hazard with removesWarning := .no, tampersProtection := .yes } : Act).offence145a2.established ∧
    (({ reward with offenceCommitted := .no } : Act).offence140).established false ∧
    (({ reward with listedOffence := .no } : Act).offence140).established false ∧
    (({ approval with publicForm := .no } : Act).offence140).established false ∧
    (({ approval with suitablePeace := .no } : Act).offence140).established false ∧
    (({ alarm with knowing := .no } : Act).offence145a1).established false ∧
    (({ alarm with abusesEmergency := .no } : Act).offence145a1).established false ∧
    (({ hazard with damageOffence := .yes } : Act).offence145a2).established false ∧
    (({ hazard with knowing := .no } : Act).offence145a2).established false := by
  decide +kernel

theorem supervision_and_professional_ban_breaches_need_each_element :
    breach.offence145a.established ∧ ({ breach with applicationFiled := .yes } : Act).prosecutable145a.established ∧
    ban.offence145c.established ∧ ({ ban with practises := .no, letsPractise := .yes } : Act).offence145c.established ∧
    (({ breach with underSupervision := .no } : Act).offence145a).established false ∧
    (({ breach with violatesInstruction := .no } : Act).offence145a).established false ∧
    (({ breach with endangersPurpose := .no } : Act).offence145a).established false ∧
    breach.prosecutable145a.established false ∧
    (({ ban with bannedByCourt := .no } : Act).offence145c).established false ∧
    (({ ban with practises := .no } : Act).offence145c).established false ∧
    (({ ban with intent := .no } : Act).offence145c).established false := by
  decide +kernel

private def demo (id description : String) (h : Act) : PackageCase :=
  ⟨"stgb-" ++ id, description, h.findings, none, [],
    ["Vorsatz und Wissentlichkeit, Unbefugtheit, die Art der Bezeichnung, Uniform oder Verwahrung, die Katalogtaten des § 140, die Rechtmäßigkeit der Diensthandlung, Vermeidbarkeit und Zumutbarkeit im Irrtumsfall, die Führungsaufsicht samt Weisung und Strafantrag sowie die strafgerichtliche Untersagung sind festgestellt."]⟩

def cases : List PackageCase := [
  demo "132a-title" "Der Täter nennt sich unbefugt Doktor der Medizin." title,
  demo "132a-profession" "Der Täter führt unbefugt die Berufsbezeichnung Rechtsanwalt." { title with usesTitle := .no, usesProfession := .yes },
  demo "132a-expert" "Der Täter wirbt unbefugt als öffentlich bestellter Sachverständiger." { title with usesTitle := .no, usesExpert := .yes },
  demo "132a-uniform" "Der Täter trägt unbefugt eine Polizeiuniform." { title with usesTitle := .no, wearsUniform := .yes },
  demo "132a-similar" "Der Täter führt eine dem Titel zum Verwechseln ähnliche Bezeichnung." { title with usesTitle := .no, similarDesignation := .yes },
  demo "132a-church-uniform" "Der Täter trägt unbefugt eine Amtstracht einer Kirche." { title with usesTitle := .no, churchUniform := .yes },
  demo "132a-similar-uniform" "Der Täter trägt eine der Polizeiuniform zum Verwechseln ähnliche Uniform." { title with usesTitle := .no, similarUniform := .yes },
  demo "132a-authorised" "Der Täter ist zum Führen des Titels befugt." { title with unauthorised := .no },
  demo "133-custody" "Der Täter zerstört eine Akte in der Verwahrung einer Behörde." custody,
  demo "133-withdraw" "Der Täter entzieht die Akte der dienstlichen Verfügung." { custody with damagesObject := .no, withdrawsObject := .yes },
  demo "133-church" "Der Täter beschädigt ein Kirchenbuch in amtlicher Verwahrung einer Kirche." { custody with inCustody := .no, churchCustody := .yes },
  demo "133-entrusted" "Der Amtsträger zerstört die ihm anvertraute Akte." { custody with entrusted := .yes },
  demo "133-no-custody" "Die Sache befindet sich nicht in dienstlicher Verwahrung." { custody with inCustody := .no },
  demo "134-notice" "Der Täter reißt einen amtlichen Aushang ab." notice,
  demo "134-no-knowledge" "Der Täter handelt nicht wissentlich." { notice with knowing := .no },
  demo "136-seizure" "Der Schuldner schafft die gepfändete Sache beiseite." seizure,
  demo "136-seal" "Der Täter löst das Siegel an der versiegelten Tür ab." stamp,
  demo "136-seal-void" "Der Täter hebt den Verschluss des Siegels auf, ohne es zu beschädigen." { stamp with sealDamaged := .no, sealVoided := .yes },
  demo "136-unlawful" "Die Pfändung war keine rechtmäßige Diensthandlung." { seizure with unlawfulOfficialAct := .yes },
  demo "136-unlawful-mistaken" "Die Pfändung war rechtswidrig, der Täter hielt sie für rechtmäßig." { seizure with unlawfulOfficialAct := .yes, assumesLawful := .yes },
  demo "136-avoidable-error" "Der Täter hält die rechtmäßige Pfändung vermeidbar irrig für rechtswidrig." { seizure with errUnlawful := .yes, errAvoidable := .yes },
  demo "136-excused-error" "Der Täter irrt unvermeidbar, und ein Rechtsbehelf war ihm nicht zuzumuten." { seizure with errUnlawful := .yes },
  demo "136-remedy-error" "Der Täter irrt unvermeidbar, ein Rechtsbehelf wäre aber zumutbar gewesen." { seizure with errUnlawful := .yes, remedyReasonable := .yes },
  demo "140-reward" "Der Täter belohnt einen Dritten für eine begangene Straftat nach § 126 Absatz 1." reward,
  demo "140-approval" "Der Täter billigt öffentlich eine solche Tat in einer zur Friedensstörung geeigneten Weise." approval,
  demo "140-child-abuse" "Der Täter billigt öffentlich eine Tat nach § 176 Absatz 1." { approval with listedOffence := .no, childAbuseOffence := .yes },
  demo "140-not-committed" "Die belohnte Tat wurde weder begangen noch in strafbarer Weise versucht." { reward with offenceCommitted := .no },
  demo "140-private" "Das Billigen ist weder öffentlich noch durch einen Inhalt erfolgt." { approval with publicForm := .no },
  demo "145-alarm" "Der Täter wählt wissentlich grundlos den Notruf." alarm,
  demo "145-feign" "Der Täter täuscht einen Unglücksfall vor." { alarm with abusesEmergency := .no, feignsNeed := .yes },
  demo "145-hazard" "Der Täter beseitigt ein Warnschild vor einer Gefahrenstelle." hazard,
  demo "145-protection" "Der Täter macht eine Schutzvorrichtung unbrauchbar." { hazard with removesWarning := .no, tampersProtection := .yes },
  demo "145-damage" "Die Tat ist zugleich als Sachbeschädigung strafbar." { hazard with damageOffence := .yes },
  demo "145-negligent" "Der Täter handelt nicht absichtlich oder wissentlich." { alarm with knowing := .no },
  demo "145a-breach" "Der Verurteilte missachtet die Weisung, sich nicht in der Nähe der Schule aufzuhalten." breach,
  demo "145a-application" "Die Aufsichtsstelle hat Strafantrag gestellt." { breach with applicationFiled := .yes },
  demo "145a-no-danger" "Der Zweck der Maßregel wird nicht gefährdet." { breach with endangersPurpose := .no },
  demo "145c-ban" "Der Täter übt trotz strafgerichtlichen Berufsverbots seinen Beruf aus." ban,
  demo "145c-via-other" "Der Täter lässt den Beruf durch einen Strohmann ausüben." { ban with practises := .no, letsPractise := .yes },
  demo "145c-no-ban" "Dem Täter ist die Ausübung nicht strafgerichtlich untersagt." { ban with bannedByCourt := .no }
]

end Examples

def package : Package := ⟨"public-order-three",
  "Straftaten gegen die öffentliche Ordnung nach §§ 132a bis 145c StGB",
  Examples.cases⟩

end GermanLegalLean.StGB.PublicOrderThree
