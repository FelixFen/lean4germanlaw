import GermanLegalLean.Statutes.StGB.Mitigation

namespace GermanLegalLean.StGB.PublicOrderTwo

open BGB (Branch Package PackageCase)
open Mitigation (Range)

-- § 126a
abbrev s126aHead := "stgb.126a.1.1.disseminating-personal-data-in-a-suitable-manner"
abbrev s126an1 := "stgb.126a.1.1.1.danger-of-a-felony"
abbrev s126an2 := "stgb.126a.1.1.2.danger-of-another-listed-offence"
abbrev s126a1 := "stgb.126a.1.1.endangering-dissemination-of-personal-data"
abbrev s126a2 := "stgb.126a.2.1.data-not-generally-accessible"
abbrev s126a3 := "stgb.126a.3.1.social-adequacy-clause"
-- § 127
abbrev s127s1 := "stgb.127.1.1.operating-a-criminal-trading-platform"
abbrev s127s2 := "stgb.127.1.2.unlawful-acts-in-the-sense-of-sentence-1"
abbrev s127n1 := "stgb.127.1.2.1.felonies"
abbrev s127n2 := "stgb.127.1.2.2.listed-misdemeanours"
abbrev s127a := "stgb.127.1.2.2.a.misdemeanours-of-the-criminal-code"
abbrev s127b := "stgb.127.1.2.2.b.anti-doping-act"
abbrev s127c := "stgb.127.1.2.2.c.narcotics-act"
abbrev s127d := "stgb.127.1.2.2.d.precursor-monitoring-act"
abbrev s127e := "stgb.127.1.2.2.e.new-psychoactive-substances-act"
abbrev s127f := "stgb.127.1.2.2.f.medicinal-products-act"
abbrev s127g := "stgb.127.1.2.2.g.weapons-act"
abbrev s127h := "stgb.127.1.2.2.h.explosives-act"
abbrev s127i := "stgb.127.1.2.2.i.explosive-precursors-act"
abbrev s127j := "stgb.127.1.2.2.j.cultural-property-protection-act"
abbrev s127k := "stgb.127.1.2.2.k.trademark-act"
abbrev s127l := "stgb.127.1.2.2.l.design-act"
abbrev s127p2 := "stgb.127.2.1.trading-platform-defined"
abbrev s127p3 := "stgb.127.3.1.commercial-or-gang-operation"
abbrev s127p4 := "stgb.127.4.1.knowing-or-intending-felonies"
-- § 128
abbrev s128a := "stgb.128.1.forming-or-commanding-an-armed-group"
abbrev s128b := "stgb.128.1.joining-supplying-or-supporting-an-armed-group"
abbrev s128c := "stgb.128.1.punishment-for-armed-groups"
-- § 129
abbrev s129p1s1 := "stgb.129.1.1.founding-or-joining-a-criminal-association"
abbrev s129p1s2 := "stgb.129.1.2.supporting-or-recruiting-for-a-criminal-association"
abbrev s129p2 := "stgb.129.2.1.association-defined"
abbrev s129p3 := "stgb.129.3.1.exclusions-from-paragraph-1"
abbrev s129p3n1 := "stgb.129.3.1.1.political-party"
abbrev s129p3n2 := "stgb.129.3.1.2.crimes-only-of-minor-significance"
abbrev s129p3n3 := "stgb.129.3.1.3.offences-of-sections-84-to-87"
abbrev s129p4 := "stgb.129.4.1.attempted-founding"
abbrev s129p5s1 := "stgb.129.5.1.especially-serious-cases"
abbrev s129p5s2 := "stgb.129.5.2.ringleaders-and-backers"
abbrev s129p5s3 := "stgb.129.5.3.catalogue-crimes-of-the-code-of-criminal-procedure"
abbrev s129p6 := "stgb.129.6.1.dispensing-with-punishment-for-minor-participants"
abbrev s129p7 := "stgb.129.7.1.discretionary-mitigation-or-dispensing"
abbrev s129p7n1 := "stgb.129.7.1.1.preventing-the-association-or-its-crimes"
abbrev s129p7n2 := "stgb.129.7.1.2.disclosing-knowledge-in-time"
abbrev s129p7t := "stgb.129.7.1.no-punishment-when-the-aim-is-reached"
-- § 129a
abbrev s129aA1h := "stgb.129a.1.1.founding-an-association-for-capital-crimes"
abbrev s129aA1n1 := "stgb.129a.1.1.1.homicide-genocide-crimes-against-humanity-war-crimes"
abbrev s129aA1n2 := "stgb.129a.1.1.2.kidnapping-for-ransom-and-hostage-taking"
abbrev s129aA1t := "stgb.129a.1.1.founding-or-joining-a-terrorist-association"
abbrev s129aA2h := "stgb.129a.2.1.founding-an-association-for-serious-crimes"
abbrev s129aA2n1 := "stgb.129a.2.1.1.serious-bodily-harm"
abbrev s129aA2n2 := "stgb.129a.2.1.2.damage-and-public-danger-offences"
abbrev s129aA2n3 := "stgb.129a.2.1.3.environmental-crimes"
abbrev s129aA2n4 := "stgb.129a.2.1.4.war-weapons-control-act"
abbrev s129aA2n5 := "stgb.129a.2.1.5.weapons-act"
abbrev s129aA2n6 := "stgb.129a.2.1.6.nuclear-and-radiation-offences"
abbrev s129aA2m := "stgb.129a.2.1.joining-an-association-for-serious-crimes"
abbrev s129aA2aim := "stgb.129a.2.1.terrorist-aim"
abbrev s129aA2dmg := "stgb.129a.2.1.capable-of-damaging-a-state"
abbrev s129aA3 := "stgb.129a.3.1.association-aimed-at-threatening-crimes"
abbrev s129aA4 := "stgb.129a.4.1.ringleaders-and-backers"
abbrev s129aA5s1 := "stgb.129a.5.1.supporting-a-terrorist-association"
abbrev s129aA5s2 := "stgb.129a.5.2.attempted-support"
abbrev s129aA5s3 := "stgb.129a.5.3.recruiting-for-a-terrorist-association"
abbrev s129aA6 := "stgb.129a.6.1.discretionary-mitigation-for-minor-participants"
abbrev s129aA7 := "stgb.129a.7.1.active-repentance-as-in-section-129"
abbrev s129aA8 := "stgb.129a.8.1.disqualification-from-office"
abbrev s129aA9 := "stgb.129a.9.1.supervision-of-conduct"
-- § 129b
abbrev s129bs1 := "stgb.129b.1.1.associations-abroad-covered"
abbrev s129bs2 := "stgb.129b.1.2.non-eu-associations-need-a-domestic-link"
abbrev s129bs3 := "stgb.129b.1.3.prosecution-only-with-authorisation"
abbrev s129bs4 := "stgb.129b.1.4.authorisation-individual-or-general"
abbrev s129bs5 := "stgb.129b.1.5.criteria-for-the-authorisation"
abbrev s129bp2 := "stgb.129b.2.1.third-party-confiscation-under-74a"
-- § 130
abbrev s130p1h := "stgb.130.1.1.suitable-to-disturb-the-public-peace"
abbrev s130p1n1 := "stgb.130.1.1.1.incitement-against-a-group"
abbrev s130p1n2 := "stgb.130.1.1.2.attack-on-human-dignity"
abbrev s130p1t := "stgb.130.1.1.incitement-to-hatred"
abbrev s130p2h := "stgb.130.2.1.distributing-hate-content"
abbrev s130p2n1 := "stgb.130.2.1.1.distributing-or-offering-content"
abbrev s130p2n1a := "stgb.130.2.1.1.a.content-inciting-hatred"
abbrev s130p2n1b := "stgb.130.2.1.1.b.content-calling-for-violence"
abbrev s130p2n1c := "stgb.130.2.1.1.c.content-attacking-human-dignity"
abbrev s130p2n2 := "stgb.130.2.1.2.preparing-hate-content"
abbrev s130p3 := "stgb.130.3.1.approving-denying-or-minimising-nazi-genocide"
abbrev s130p4 := "stgb.130.4.1.glorifying-nazi-rule"
abbrev s130p5 := "stgb.130.5.1.denying-international-crimes-against-groups"
abbrev s130p6 := "stgb.130.6.1.content-of-paragraphs-3-to-5"
abbrev s130p7 := "stgb.130.7.1.attempt-in-the-cases-of-paragraph-2-number-1"
abbrev s130p8 := "stgb.130.8.1.social-adequacy-clause"
-- § 130a
abbrev s130aA1 := "stgb.130a.1.1.distributing-instructions-for-offences"
abbrev s130aA2h := "stgb.130a.2.1.equally-punishable-instruction-offences"
abbrev s130aA2n1 := "stgb.130a.2.1.1.distributing-suitable-instructions"
abbrev s130aA2n2 := "stgb.130a.2.1.2.giving-instructions-publicly"
abbrev s130aA2t := "stgb.130a.2.1.purpose-of-promoting-willingness"
abbrev s130aA3 := "stgb.130a.3.1.social-adequacy-clause"
-- § 131
abbrev s131h := "stgb.131.1.1.depicting-violence"
abbrev s131n1 := "stgb.131.1.1.1.violence-depicting-content"
abbrev s131n1a := "stgb.131.1.1.1.a.distributing-or-making-public"
abbrev s131n1b := "stgb.131.1.1.1.b.offering-to-minors"
abbrev s131n2 := "stgb.131.1.1.2.preparing-violence-content"
abbrev s131s2 := "stgb.131.1.2.attempt-in-the-cases-of-number-1"
abbrev s131p2 := "stgb.131.2.1.reporting-on-current-events-or-history"
abbrev s131p3a := "stgb.131.3.1.guardians-exempt-from-offering-to-minors"
abbrev s131p3b := "stgb.131.3.1.guardian-grossly-breaching-the-duty-to-educate"
-- § 132
abbrev s132a := "stgb.132.1.assuming-the-exercise-of-a-public-office"
abbrev s132b := "stgb.132.1.acting-in-the-capacity-of-a-public-office"
abbrev s132c := "stgb.132.1.punishment-for-usurping-an-office"

def upTo (months : Nat) : Range := { maxMonths := months, fineMaxRates := some 360 }
def span (lo hi : Nat) : Range := { minMonths := lo, maxMonths := hi }
def atLeast (lo : Nat) : Range := { minMonths := lo }

structure Act where
  actor : String
  intent : Evidence := .yes
  attempted : Evidence := .no
  heavierProvision : Evidence := .no
  sentenceMonths : Nat := 0
  socialAdequacy : Evidence := .no
  -- § 126a
  spreadsData : Evidence := .no
  personalData : Evidence := .no
  suitableDanger : Evidence := .no
  dangerFelony : Evidence := .no
  dangerOther : Evidence := .no
  dataNotAccessible : Evidence := .no
  -- § 127
  operatesPlatform : Evidence := .no
  infrastructure : Evidence := .no
  platformPurpose : Evidence := .no
  purposeFelonies : Evidence := .no
  misdA : Evidence := .no
  misdB : Evidence := .no
  misdC : Evidence := .no
  misdD : Evidence := .no
  misdE : Evidence := .no
  misdF : Evidence := .no
  misdG : Evidence := .no
  misdH : Evidence := .no
  misdI : Evidence := .no
  misdJ : Evidence := .no
  misdK : Evidence := .no
  misdL : Evidence := .no
  commercial : Evidence := .no
  gangMember : Evidence := .no
  knowsFelonyPurpose : Evidence := .no
  -- § 128
  unauthorised : Evidence := .no
  armedGroup : Evidence := .no
  forms : Evidence := .no
  commands : Evidence := .no
  joins : Evidence := .no
  supplies : Evidence := .no
  supportsGroup : Evidence := .no
  -- § 129
  foundsAssoc : Evidence := .no
  memberAssoc : Evidence := .no
  supportsAssoc : Evidence := .no
  recruitsAssoc : Evidence := .no
  longTerm : Evidence := .no
  moreThanTwo : Evidence := .no
  commonInterest : Evidence := .no
  crimePurpose : Evidence := .no
  party : Evidence := .no
  minorPurpose : Evidence := .no
  sec84to87 : Evidence := .no
  ringleader : Evidence := .no
  severeCase : Evidence := .no
  rebutted : Evidence := .no
  serious100b : Evidence := .no
  minorGuilt : Evidence := .no
  effortPrevent : Evidence := .no
  disclosesInTime : Evidence := .no
  goalReached : Evidence := .no
  -- § 129a
  pHomicide : Evidence := .no
  pKidnap : Evidence := .no
  pBodily : Evidence := .no
  pDamage : Evidence := .no
  pEnvironment : Evidence := .no
  pWarWeapons : Evidence := .no
  pFirearms : Evidence := .no
  pNuclear : Evidence := .no
  terrorAim : Evidence := .no
  stateDamage : Evidence := .no
  pThreat : Evidence := .no
  -- § 129b
  foreignAssoc : Evidence := .no
  euAssoc : Evidence := .no
  domesticActivity : Evidence := .no
  offenderGerman : Evidence := .no
  victimGerman : Evidence := .no
  presentDomestic : Evidence := .no
  authorised : Evidence := .no
  authIndividual : Evidence := .no
  authGeneral : Evidence := .no
  valuesBreach : Evidence := .no
  reprehensible : Evidence := .no
  thirdParty74a : Evidence := .no
  -- § 130
  suitablePeace : Evidence := .no
  targetGroup : Evidence := .no
  incitesHatred : Evidence := .no
  callsViolence : Evidence := .no
  attacksDignity : Evidence := .no
  distributes : Evidence := .no
  offersMinor : Evidence := .no
  contentHate : Evidence := .no
  contentViolence : Evidence := .no
  contentDignity : Evidence := .no
  prepares : Evidence := .no
  purposeUse : Evidence := .no
  nsGenocide : Evidence := .no
  approvesNS : Evidence := .no
  publicOrAssembly : Evidence := .no
  glorifiesNS : Evidence := .no
  victimDignity : Evidence := .no
  peaceDisturbed : Evidence := .no
  vstgbAct : Evidence := .no
  approvesVstgb : Evidence := .no
  suitableIncite : Evidence := .no
  contentOfAbs345 : Evidence := .no
  -- § 130a
  contentInstruction : Evidence := .no
  determinedToPromote : Evidence := .no
  publicInstruction : Evidence := .no
  purposeToPromote : Evidence := .no
  -- § 131
  violenceContent : Evidence := .no
  glorifying : Evidence := .no
  reportingHistory : Evidence := .no
  guardianActs : Evidence := .no
  dutyBreach : Evidence := .no
  -- § 132
  assumesOffice : Evidence := .no
  actsOfficeOnly : Evidence := .no
  deriving Repr

private def f (label : String) (e : Evidence) (src : String) : Guard := Guard.fact label e [src]

def Act.social (h : Act) (s : String) : Guard :=
  f "Handlung dient der staatsbürgerlichen Aufklärung, der Abwehr verfassungswidriger Bestrebungen, der Kunst, Wissenschaft, Forschung oder Lehre, der Berichterstattung über Zeitgeschehen oder Geschichte oder ähnlichen Zwecken (§ 86 Abs. 4)" h.socialAdequacy s

-- § 126a
def Act.head126a (h : Act) (s : String) : Guard := .all [f "Vorsatz" h.intent s,
  f "Öffentlich, in einer Versammlung oder durch Verbreiten eines Inhalts" h.spreadsData s,
  f "Personenbezogene Daten einer anderen Person" h.personalData s,
  f "Art und Weise geeignet und nach den Umständen bestimmt, die Person oder eine nahestehende Person einer Gefahr auszusetzen" h.suitableDanger s]
def Act.felony126a (h : Act) (s : String) : Guard := f "Gefahr eines gegen sie gerichteten Verbrechens" h.dangerFelony s
def Act.other126a (h : Act) (s : String) : Guard :=
  f "Gefahr einer sonstigen rechtswidrigen Tat gegen die sexuelle Selbstbestimmung, körperliche Unversehrtheit, persönliche Freiheit oder gegen eine Sache von bedeutendem Wert" h.dangerOther s
def Act.base126a (h : Act) (s : String) : Guard := .all [h.head126a s, .any [h.felony126a s, h.other126a s]]
def Act.open126a (h : Act) : Guard := .all [h.base126a s126a1, .neg (h.social s126a1),
  .neg (f "Nicht allgemein zugängliche Daten" h.dataNotAccessible s126a1)]
def Act.closed126a (h : Act) : Guard := .all [h.base126a s126a2, .neg (h.social s126a2),
  f "Nicht allgemein zugängliche Daten" h.dataNotAccessible s126a2]
def Act.exempt126a (h : Act) : Guard := .all [h.base126a s126a3, h.social s126a3]

-- § 127
def Act.infra127 (h : Act) (s : String) : Guard :=
  f "Virtuelle Infrastruktur, die Gelegenheit bietet, Menschen, Waren, Dienstleistungen oder Inhalte anzubieten oder auszutauschen" h.infrastructure s
def Act.felonies127 (h : Act) (s : String) : Guard := f "Zieltaten sind Verbrechen" h.purposeFelonies s
def Act.letter127 (h : Act) (i : Nat) (s : String) : Guard :=
  let e := [h.misdA, h.misdB, h.misdC, h.misdD, h.misdE, h.misdF, h.misdG, h.misdH, h.misdI, h.misdJ, h.misdK, h.misdL].getD i .no
  f s!"Zieltaten sind Vergehen nach Katalog Buchstabe {["a", "b", "c", "d", "e", "f", "g", "h", "i", "j", "k", "l"].getD i "?"}" e s
def Act.misd127 (h : Act) (s : String) : Guard := .any ((List.range 12).map fun i => h.letter127 i s)
def Act.catalogue127 (h : Act) (s : String) : Guard := .any [h.felonies127 s, h.misd127 s]
def Act.base127 (h : Act) (s : String) : Guard := .all [f "Vorsatz" h.intent s,
  f "Handelsplattform im Internet betrieben" h.operatesPlatform s, h.infra127 s,
  f "Zweck darauf ausgerichtet, die Begehung rechtswidriger Taten zu ermöglichen oder zu fördern" h.platformPurpose s,
  h.catalogue127 s]
def Act.offence127 (h : Act) : Guard := .all [h.base127 s127s1,
  .neg (f "In anderen Vorschriften mit schwererer Strafe bedroht" h.heavierProvision s127s1)]
def Act.commercial127 (h : Act) : Guard := .all [h.base127 s127p3,
  .any [f "Gewerbsmäßig" h.commercial s127p3, f "Mitglied einer Bande, die sich zur fortgesetzten Begehung solcher Taten verbunden hat" h.gangMember s127p3]]
def Act.knowing127 (h : Act) : Guard := .all [h.base127 s127p4,
  f "Absicht oder Wissen, dass der Zweck der Plattform die Ermöglichung oder Förderung von Verbrechen ist" h.knowsFelonyPurpose s127p4,
  h.felonies127 s127p4]

-- § 128
def Act.core128 (h : Act) (s : String) : Guard := .all [f "Vorsatz" h.intent s,
  f "Unbefugt" h.unauthorised s, f "Gruppe, die über Waffen oder andere gefährliche Werkzeuge verfügt" h.armedGroup s]
def Act.form128 (h : Act) (s : String) : Guard := .all [h.core128 s,
  .any [f "Bildet" h.forms s, f "Befehligt" h.commands s]]
def Act.join128 (h : Act) (s : String) : Guard := .all [h.core128 s,
  .any [f "Schließt sich an" h.joins s, f "Versorgt mit Waffen oder Geld" h.supplies s, f "Unterstützt sonst" h.supportsGroup s]]
def Act.offence128 (h : Act) : Guard := .any [h.form128 s128c, h.join128 s128c]

-- § 129
def Act.assoc129 (h : Act) (s : String) : Guard := .all [
  f "Auf längere Dauer angelegter organisierter Zusammenschluss" h.longTerm s,
  f "Mehr als zwei Personen" h.moreThanTwo s,
  f "Verfolgung eines übergeordneten gemeinsamen Interesses" h.commonInterest s]
def Act.purpose129 (h : Act) (s : String) : Guard :=
  f "Zweck oder Tätigkeit auf Straftaten gerichtet, die im Höchstmaß mit Freiheitsstrafe von mindestens zwei Jahren bedroht sind" h.crimePurpose s
def Act.party129 (h : Act) (s : String) : Guard :=
  f "Politische Partei, die das Bundesverfassungsgericht nicht für verfassungswidrig erklärt hat" h.party s
def Act.minor129 (h : Act) (s : String) : Guard :=
  f "Begehung von Straftaten nur Zweck oder Tätigkeit von untergeordneter Bedeutung" h.minorPurpose s
def Act.sec84129 (h : Act) (s : String) : Guard :=
  f "Zwecke oder Tätigkeit betreffen Straftaten nach den §§ 84 bis 87" h.sec84to87 s
def Act.excluded129 (h : Act) (s : String) : Guard := .any [h.party129 s, h.minor129 s, h.sec84129 s]
def Act.core129 (h : Act) (s : String) : Guard := .all [f "Vorsatz" h.intent s, h.assoc129 s, h.purpose129 s,
  .neg (h.excluded129 s)]
def Act.found129 (h : Act) (s : String) : Guard := .all [h.core129 s,
  .any [f "Gründet die Vereinigung" h.foundsAssoc s, f "Beteiligt sich als Mitglied" h.memberAssoc s]]
def Act.support129 (h : Act) (s : String) : Guard := .all [h.core129 s,
  .any [f "Unterstützt die Vereinigung" h.supportsAssoc s, f "Wirbt um Mitglieder oder Unterstützer" h.recruitsAssoc s]]
def Act.attempt129 (h : Act) (s : String) : Guard := .all [h.core129 s,
  f "Unmittelbares Ansetzen zur Gründung" h.attempted s]
def Act.any129 (h : Act) (s : String) : Guard := .any [h.found129 s, h.support129 s, h.attempt129 s]
def Act.exclusion129 (h : Act) (s : String) : Guard := .all [f "Vorsatz" h.intent s, h.assoc129 s, h.purpose129 s, h.excluded129 s]
def Act.rule129 (h : Act) (s : String) : Guard := .all [h.found129 s,
  f "Rädelsführer oder Hintermann der Vereinigung" h.ringleader s,
  .neg (f "Indizwirkung widerlegt" h.rebutted s)]
def Act.severe129 (h : Act) : Guard := .all [h.found129 s129p5s1,
  .any [f "Besonders schwerer Fall nach Gesamtwürdigung" h.severeCase s129p5s1, h.rule129 s129p5s1]]
def Act.catalogue129 (h : Act) : Guard := .all [h.found129 s129p5s3,
  f "Zweck oder Tätigkeit auf Katalogtaten des § 100b Abs. 2 StPO gerichtet" h.serious100b s129p5s3]
def Act.dispense129 (h : Act) : Guard := .all [h.any129 s129p6,
  f "Schuld gering und Mitwirkung von untergeordneter Bedeutung" h.minorGuilt s129p6]
def Act.effort129 (h : Act) (s : String) : Guard :=
  f "Freiwilliges und ernsthaftes Bemühen, das Fortbestehen der Vereinigung oder eine ihren Zielen entsprechende Straftat zu verhindern" h.effortPrevent s
def Act.disclose129 (h : Act) (s : String) : Guard :=
  f "Wissen freiwillig und so rechtzeitig einer Dienststelle offenbart, dass geplante Straftaten noch verhindert werden können" h.disclosesInTime s
def Act.repent129 (h : Act) : Guard := .all [h.any129 s129p7, .any [h.effort129 s129p7, h.disclose129 s129p7]]
def Act.spared129 (h : Act) : Guard := .all [h.any129 s129p7t, h.effort129 s129p7t,
  f "Ziel erreicht oder ohne sein Bemühen erreicht" h.goalReached s129p7t]

-- § 129a
def Act.cap129a (h : Act) (s : String) : Guard := .any [
  f "Mord, Totschlag, Völkermord, Verbrechen gegen die Menschlichkeit oder Kriegsverbrechen" h.pHomicide s,
  f "Straftaten nach § 239a oder § 239b" h.pKidnap s]
def Act.serious129a (h : Act) (s : String) : Guard := .any [
  f "Gefährliche oder schwere Körperverletzungen" h.pBodily s,
  f "Sachbeschädigung, Störung öffentlicher Betriebe oder gemeingefährliche Straftaten" h.pDamage s,
  f "Straftaten gegen die Umwelt nach § 330a" h.pEnvironment s,
  f "Straftaten nach dem Gesetz über die Kontrolle von Kriegswaffen" h.pWarWeapons s,
  f "Straftaten nach dem Waffengesetz" h.pFirearms s,
  f "Straftaten nach § 310 oder § 328" h.pNuclear s]
def Act.terror129a (h : Act) (s : String) : Guard := .all [
  f "Tat bestimmt, die Bevölkerung einzuschüchtern, eine Behörde zu nötigen oder staatliche Grundstrukturen zu beseitigen oder erheblich zu beeinträchtigen" h.terrorAim s,
  f "Art der Begehung oder Auswirkungen können einen Staat oder eine internationale Organisation erheblich schädigen" h.stateDamage s]
def Act.base129a (h : Act) (s : String) : Guard := .all [f "Vorsatz" h.intent s, h.assoc129 s]
def Act.foundsA (h : Act) (s : String) : Guard := f "Gründet die Vereinigung" h.foundsAssoc s
def Act.memberA (h : Act) (s : String) : Guard := f "Beteiligt sich als Mitglied" h.memberAssoc s
def Act.crime1129a (h : Act) (s : String) : Guard := .all [h.base129a s, h.cap129a s, .any [h.foundsA s, h.memberA s]]
def Act.crime2129a (h : Act) (s : String) : Guard := .all [h.base129a s, h.serious129a s, h.terror129a s, .any [h.foundsA s, h.memberA s]]
def Act.crime3129a (h : Act) (s : String) : Guard := .all [h.base129a s,
  f "Zwecke oder Tätigkeit darauf gerichtet, eine der in Absatz 1 und 2 bezeichneten Straftaten anzudrohen" h.pThreat s,
  .any [h.foundsA s, h.memberA s]]
def Act.crimes129a (h : Act) (s : String) : Guard := .any [h.crime1129a s, h.crime2129a s, h.crime3129a s]
def Act.kind129a (h : Act) (s : String) : Guard := .any [h.cap129a s, .all [h.serious129a s, h.terror129a s]]
def Act.supportA (h : Act) (s : String) : Guard := f "Unterstützt die Vereinigung" h.supportsAssoc s
def Act.support1129a (h : Act) (s : String) : Guard := .all [h.base129a s, h.kind129a s, h.supportA s]
def Act.support3129a (h : Act) (s : String) : Guard := .all [h.base129a s,
  f "Zwecke oder Tätigkeit darauf gerichtet, eine der in Absatz 1 und 2 bezeichneten Straftaten anzudrohen" h.pThreat s, h.supportA s]
def Act.attempt129a (h : Act) (s : String) : Guard := .all [h.base129a s, f "Unmittelbares Ansetzen zur Unterstützung" h.attempted s,
  .any [h.kind129a s, f "Zwecke oder Tätigkeit darauf gerichtet, eine der in Absatz 1 und 2 bezeichneten Straftaten anzudrohen" h.pThreat s]]
def Act.recruit129a (h : Act) (s : String) : Guard := .all [h.base129a s, h.kind129a s,
  f "Wirbt um Mitglieder oder Unterstützer" h.recruitsAssoc s]
def Act.offence129a (h : Act) (s : String) : Guard := .any [h.crimes129a s, h.support1129a s, h.support3129a s,
  h.attempt129a s, h.recruit129a s]
def Act.ringleader129a (h : Act) (s : String) : Guard := f "Rädelsführer oder Hintermann" h.ringleader s
def Act.leader12 (h : Act) : Guard := .all [.any [h.crime1129a s129aA4, h.crime2129a s129aA4], h.ringleader129a s129aA4]
def Act.leader3 (h : Act) : Guard := .all [h.crime3129a s129aA4, h.ringleader129a s129aA4]
def Act.mildMinor129a (h : Act) : Guard := .all [.any [h.crimes129a s129aA6, h.support1129a s129aA6, h.support3129a s129aA6, h.attempt129a s129aA6],
  f "Schuld gering und Mitwirkung von untergeordneter Bedeutung" h.minorGuilt s129aA6]
def Act.repent129a (h : Act) : Guard := .all [h.offence129a s129aA7,
  .any [h.effort129 s129aA7, h.disclose129 s129aA7]]
def Act.disqualify129a (h : Act) : Guard := .all [h.offence129a s129aA8,
  Guard.check "Freiheitsstrafe von mindestens sechs Monaten" (6 ≤ h.sentenceMonths)]
def Act.supervise129a (h : Act) : Guard := .any [h.crime1129a s129aA9, h.crime2129a s129aA9, h.support1129a s129aA9,
  h.support3129a s129aA9, h.attempt129a s129aA9, h.recruit129a s129aA9]

-- § 129b
def Act.offences129b (h : Act) (s : String) : Guard := .any [h.any129 s, h.offence129a s]
def Act.link129b (h : Act) (s : String) : Guard := .any [
  f "Tat durch eine im Inland ausgeübte Tätigkeit begangen" h.domesticActivity s,
  f "Täter ist Deutscher" h.offenderGerman s, f "Opfer ist Deutscher" h.victimGerman s,
  f "Täter befindet sich im Inland" h.presentDomestic s]
def Act.nonEu129b (h : Act) (s : String) : Guard := .all [
  f "Vereinigung im Ausland" h.foreignAssoc s, .neg (f "Vereinigung in einem Mitgliedstaat der Europäischen Union" h.euAssoc s),
  h.offences129b s]
def Act.covered129b (h : Act) : Guard := .all [f "Vereinigung im Ausland" h.foreignAssoc s129bs1, h.offences129b s129bs1]
def Act.domestic129b (h : Act) : Guard := .all [h.nonEu129b s129bs2, h.link129b s129bs2]
def Act.prosecutable129b (h : Act) : Guard := .all [h.nonEu129b s129bs3, h.link129b s129bs3,
  f "Ermächtigung des Bundesministeriums der Justiz liegt vor" h.authorised s129bs3]
def Act.scope129b (h : Act) : Guard := .all [f "Ermächtigung des Bundesministeriums der Justiz liegt vor" h.authorised s129bs4,
  .any [f "Für den Einzelfall erteilt" h.authIndividual s129bs4,
    f "Allgemein für künftige Taten bezüglich einer bestimmten Vereinigung erteilt" h.authGeneral s129bs4]]
def Act.criteria129b (h : Act) : Guard := .all [h.nonEu129b s129bs5, h.link129b s129bs5,
  f "Bestrebungen gegen die Grundwerte einer die Würde des Menschen achtenden staatlichen Ordnung oder das friedliche Zusammenleben der Völker" h.valuesBreach s129bs5,
  f "Bei Abwägung aller Umstände verwerflich" h.reprehensible s129bs5]
def Act.confiscate129b (h : Act) : Guard := .all [.any [h.offences129b s129bp2],
  f "Voraussetzungen des § 74a" h.thirdParty74a s129bp2]

-- § 130
def Act.peace130 (h : Act) (s : String) : Guard := f "Eignung zur Störung des öffentlichen Friedens" h.suitablePeace s
def Act.target130 (h : Act) (s : String) : Guard :=
  f "Nationale, rassische, religiöse oder ethnisch bestimmte Gruppe, Teile der Bevölkerung oder Einzelner wegen der Zugehörigkeit" h.targetGroup s
def Act.incite130 (h : Act) (s : String) : Guard := .all [h.target130 s,
  .any [f "Zum Hass aufgestachelt" h.incitesHatred s, f "Zu Gewalt- oder Willkürmaßnahmen aufgefordert" h.callsViolence s]]
def Act.dignity130 (h : Act) (s : String) : Guard := .all [h.target130 s,
  f "Menschenwürde angegriffen durch Beschimpfen, böswilliges Verächtlichmachen oder Verleumden" h.attacksDignity s]
def Act.offence130p1 (h : Act) : Guard := .all [f "Vorsatz" h.intent s130p1t, h.peace130 s130p1t,
  .any [h.incite130 s130p1t, h.dignity130 s130p1t]]
def Act.dist130 (h : Act) (s : String) : Guard := .any [
  f "Inhalt verbreitet oder der Öffentlichkeit zugänglich gemacht" h.distributes s,
  f "Einer Person unter achtzehn Jahren angeboten, überlassen oder zugänglich gemacht" h.offersMinor s]
def Act.hate130 (h : Act) (s : String) : Guard := .all [h.target130 s, f "Inhalt stachelt zum Hass auf" h.contentHate s]
def Act.viol130 (h : Act) (s : String) : Guard := .all [h.target130 s, f "Inhalt fordert zu Gewalt- oder Willkürmaßnahmen auf" h.contentViolence s]
def Act.dign130 (h : Act) (s : String) : Guard := .all [h.target130 s, f "Inhalt greift die Menschenwürde an" h.contentDignity s]
def Act.content130 (h : Act) (s : String) : Guard := .any [h.hate130 s, h.viol130 s, h.dign130 s]
def Act.prep130 (h : Act) (s : String) : Guard := .all [
  f "Inhalt hergestellt, bezogen, geliefert, vorrätig gehalten, angeboten, beworben oder ein- oder auszuführen unternommen" h.prepares s,
  f "Um ihn zu verwenden oder eine solche Verwendung zu ermöglichen" h.purposeUse s, h.content130 s]
def Act.core130p2 (h : Act) (s : String) : Guard := .all [f "Vorsatz" h.intent s,
  .any [.all [h.dist130 s, h.content130 s], h.prep130 s]]
def Act.core130p3 (h : Act) (s : String) : Guard := .all [f "Vorsatz" h.intent s,
  f "Unter der Herrschaft des Nationalsozialismus begangene Handlung der in § 6 Abs. 1 VStGB bezeichneten Art" h.nsGenocide s,
  f "Gebilligt, geleugnet oder verharmlost" h.approvesNS s,
  f "Öffentlich oder in einer Versammlung" h.publicOrAssembly s, h.peace130 s]
def Act.core130p4 (h : Act) (s : String) : Guard := .all [f "Vorsatz" h.intent s,
  f "Öffentlich oder in einer Versammlung" h.publicOrAssembly s,
  f "Nationalsozialistische Gewalt- und Willkürherrschaft gebilligt, verherrlicht oder gerechtfertigt" h.glorifiesNS s,
  f "In einer die Würde der Opfer verletzenden Weise" h.victimDignity s,
  f "Öffentlicher Frieden tatsächlich gestört" h.peaceDisturbed s]
def Act.core130p5 (h : Act) (s : String) : Guard := .all [f "Vorsatz" h.intent s,
  f "Handlung der in den §§ 6 bis 12 VStGB bezeichneten Art" h.vstgbAct s, h.target130 s,
  f "Gebilligt, geleugnet oder gröblich verharmlost" h.approvesVstgb s,
  f "Öffentlich oder in einer Versammlung" h.publicOrAssembly s,
  f "Geeignet, zu Hass oder Gewalt aufzustacheln" h.suitableIncite s, h.peace130 s]
def Act.core130p6 (h : Act) (s : String) : Guard := .all [f "Vorsatz" h.intent s,
  f "Inhalt der in den Absätzen 3 bis 5 bezeichneten Art" h.contentOfAbs345 s,
  .any [h.dist130 s, .all [f "Inhalt hergestellt, bezogen, geliefert oder vorrätig gehalten" h.prepares s,
    f "Um ihn zu verwenden oder eine solche Verwendung zu ermöglichen" h.purposeUse s]]]
def Act.core130p7 (h : Act) (s : String) : Guard := .all [f "Vorsatz" h.intent s,
  f "Unmittelbares Ansetzen" h.attempted s, .any [h.content130 s, f "Inhalt der in den Absätzen 3 bis 5 bezeichneten Art" h.contentOfAbs345 s]]
def Act.cores130 (h : Act) (s : String) : Guard := .any [h.core130p2 s, h.core130p3 s, h.core130p4 s,
  h.core130p5 s, h.core130p6 s, h.core130p7 s]
def Act.offence130p2 (h : Act) : Guard := .all [h.core130p2 s130p2h, .neg (h.social s130p2h)]
def Act.offence130p3 (h : Act) : Guard := .all [h.core130p3 s130p3, .neg (h.social s130p3)]
def Act.offence130p4 (h : Act) : Guard := .all [h.core130p4 s130p4, .neg (h.social s130p4)]
def Act.offence130p5 (h : Act) : Guard := .all [h.core130p5 s130p5, .neg (h.social s130p5)]
def Act.offence130p6 (h : Act) : Guard := .all [h.core130p6 s130p6, .neg (h.social s130p6)]
def Act.attempt130p7 (h : Act) : Guard := .all [h.core130p7 s130p7, .neg (h.social s130p7)]
def Act.exempt130 (h : Act) : Guard := .all [.any [h.core130p2 s130p8, h.core130p3 s130p8, h.core130p4 s130p8,
  h.core130p5 s130p8, h.core130p6 s130p8, h.core130p7 s130p8], h.social s130p8]

-- § 130a
def Act.instr130a (h : Act) (s : String) : Guard :=
  f "Inhalt geeignet, als Anleitung zu einer in § 126 Abs. 1 genannten rechtswidrigen Tat zu dienen" h.contentInstruction s
def Act.spread130a (h : Act) (s : String) : Guard := f "Inhalt verbreitet oder der Öffentlichkeit zugänglich gemacht" h.distributes s
def Act.public130a (h : Act) (s : String) : Guard :=
  f "Öffentlich oder in einer Versammlung eine Anleitung zu einer in § 126 Abs. 1 genannten Tat gegeben" h.publicInstruction s
def Act.purpose130a (h : Act) (s : String) : Guard :=
  f "Um die Bereitschaft anderer zu fördern oder zu wecken, eine solche Tat zu begehen" h.purposeToPromote s
def Act.core130aA1 (h : Act) (s : String) : Guard := .all [f "Vorsatz" h.intent s, h.instr130a s,
  f "Inhalt dazu bestimmt, die Bereitschaft anderer zu fördern oder zu wecken" h.determinedToPromote s, h.spread130a s]
def Act.core130aA2 (h : Act) (s : String) : Guard := .all [f "Vorsatz" h.intent s,
  .any [.all [h.instr130a s, h.spread130a s], h.public130a s], h.purpose130a s]
def Act.offence130aA1 (h : Act) : Guard := .all [h.core130aA1 s130aA1, .neg (h.social s130aA1)]
def Act.offence130aA2 (h : Act) : Guard := .all [h.core130aA2 s130aA2h, .neg (h.social s130aA2h)]
def Act.exempt130a (h : Act) : Guard := .all [.any [h.core130aA1 s130aA3, h.core130aA2 s130aA3], h.social s130aA3]

-- § 131
def Act.violence131 (h : Act) (s : String) : Guard := .all [
  f "Inhalt schildert grausame oder sonst unmenschliche Gewalttätigkeiten gegen Menschen oder menschenähnliche Wesen" h.violenceContent s,
  f "Darstellung drückt Verherrlichung oder Verharmlosung aus oder verletzt die Menschenwürde" h.glorifying s]
def Act.pubA131 (h : Act) (s : String) : Guard := f "Verbreitet oder der Öffentlichkeit zugänglich gemacht" h.distributes s
def Act.minB131 (h : Act) (s : String) : Guard := f "Einer Person unter achtzehn Jahren angeboten, überlassen oder zugänglich gemacht" h.offersMinor s
def Act.prep131 (h : Act) (s : String) : Guard := .all [h.violence131 s,
  f "Inhalt hergestellt, bezogen, geliefert, vorrätig gehalten, angeboten, beworben oder ein- oder auszuführen unternommen" h.prepares s,
  f "Um ihn zu verwenden oder eine solche Verwendung zu ermöglichen" h.purposeUse s]
def Act.guardianOk131 (h : Act) (s : String) : Guard := .all [f "Zur Sorge für die Person Berechtigter handelt" h.guardianActs s,
  .neg (f "Erziehungspflicht gröblich verletzt" h.dutyBreach s)]
def Act.report131 (h : Act) (s : String) : Guard := f "Handlung dient der Berichterstattung über Vorgänge des Zeitgeschehens oder der Geschichte" h.reportingHistory s
def Act.core131 (h : Act) (s : String) : Guard := .all [f "Vorsatz" h.intent s,
  .any [.all [h.violence131 s, h.pubA131 s], .all [h.violence131 s, h.minB131 s, .neg (h.guardianOk131 s)], h.prep131 s]]
def Act.offence131 (h : Act) : Guard := .all [h.core131 s131h, .neg (h.report131 s131h)]
def Act.attempt131 (h : Act) : Guard := .all [f "Vorsatz" h.intent s131s2, f "Unmittelbares Ansetzen" h.attempted s131s2,
  h.violence131 s131s2, .any [h.pubA131 s131s2, h.minB131 s131s2], .neg (h.report131 s131s2)]
def Act.reporting131 (h : Act) : Guard := .all [.any [h.core131 s131p2, h.attempt131], h.report131 s131p2]
def Act.guardian131 (h : Act) : Guard := .all [h.violence131 s131p3a, h.minB131 s131p3a, h.guardianOk131 s131p3a]
def Act.breach131 (h : Act) : Guard := .all [h.violence131 s131p3b, h.minB131 s131p3b,
  f "Zur Sorge für die Person Berechtigter handelt" h.guardianActs s131p3b,
  f "Erziehungspflicht gröblich verletzt" h.dutyBreach s131p3b]

-- § 132
def Act.usurp132 (h : Act) (s : String) : Guard := .all [f "Vorsatz" h.intent s, f "Unbefugt" h.unauthorised s]
def Act.assume132 (h : Act) : Guard := .all [h.usurp132 s132a,
  f "Befasst sich mit der Ausübung eines öffentlichen Amtes" h.assumesOffice s132a]
def Act.act132 (h : Act) : Guard := .all [h.usurp132 s132b,
  f "Handlung, die nur kraft eines öffentlichen Amtes vorgenommen werden darf" h.actsOfficeOnly s132b]
def Act.offence132 (h : Act) : Guard := .any [
  .all [h.usurp132 s132c, f "Befasst sich mit der Ausübung eines öffentlichen Amtes" h.assumesOffice s132c],
  .all [h.usurp132 s132c, f "Handlung, die nur kraft eines öffentlichen Amtes vorgenommen werden darf" h.actsOfficeOnly s132c]]

def Act.found129E (h : Act) : Guard := h.found129 "probe"
def Act.support129E (h : Act) : Guard := h.support129 "probe"
def Act.attempt129E (h : Act) : Guard := h.attempt129 "probe"
def Act.exclusion129E (h : Act) : Guard := h.exclusion129 "probe"
def Act.crime1129aE (h : Act) : Guard := h.crime1129a "probe"
def Act.crime2129aE (h : Act) : Guard := h.crime2129a "probe"
def Act.crime3129aE (h : Act) : Guard := h.crime3129a "probe"
def Act.support1129aE (h : Act) : Guard := h.support1129a "probe"
def Act.attempt129aE (h : Act) : Guard := h.attempt129a "probe"
def Act.recruit129aE (h : Act) : Guard := h.recruit129a "probe"

def Act.findings (h : Act) : List (Branch String) :=
  let b := fun (id src : String) (out : String) (g : Guard) => (⟨id, [src], h.actor, out, g, none⟩ : Branch String)
  let t := fun (name : String) (r : Range) => s!"{name}: {r.text}"
  [b "stgb-126a-1-h" s126aHead "Eignung zur Gefährdung durch Verbreiten personenbezogener Daten" (h.head126a s126aHead),
   b "stgb-126a-1-1" s126an1 "Gefahr eines Verbrechens" (h.felony126a s126an1),
   b "stgb-126a-1-2" s126an2 "Gefahr einer sonstigen rechtswidrigen Tat" (h.other126a s126an2),
   b "stgb-126a-1" s126a1 (t "Gefährdendes Verbreiten personenbezogener Daten" (upTo 24)) h.open126a,
   b "stgb-126a-2" s126a2 (t "Gefährdendes Verbreiten nicht allgemein zugänglicher Daten" (upTo 36)) h.closed126a,
   b "stgb-126a-3" s126a3 "Sozialadäquanzklausel des § 86 Abs. 4 schließt die Strafbarkeit aus" h.exempt126a,
   b "stgb-127-1-1" s127s1 (t "Betreiben einer kriminellen Handelsplattform" (upTo 60)) h.offence127,
   b "stgb-127-1-2" s127s2 "Zieltaten sind Verbrechen oder Vergehen des Katalogs" (h.catalogue127 s127s2),
   b "stgb-127-1-2-1" s127n1 "Zieltaten sind Verbrechen" (h.felonies127 s127n1),
   b "stgb-127-1-2-2" s127n2 "Zieltaten sind Vergehen des Katalogs" (h.misd127 s127n2),
   b "stgb-127-1-2-2-a" s127a "Vergehen nach dem Strafgesetzbuch" (h.letter127 0 s127a),
   b "stgb-127-1-2-2-b" s127b "Vergehen nach dem Anti-Doping-Gesetz" (h.letter127 1 s127b),
   b "stgb-127-1-2-2-c" s127c "Vergehen nach dem Betäubungsmittelgesetz" (h.letter127 2 s127c),
   b "stgb-127-1-2-2-d" s127d "Vergehen nach dem Grundstoffüberwachungsgesetz" (h.letter127 3 s127d),
   b "stgb-127-1-2-2-e" s127e "Vergehen nach dem Neue-psychoaktive-Stoffe-Gesetz" (h.letter127 4 s127e),
   b "stgb-127-1-2-2-f" s127f "Vergehen nach dem Arzneimittelgesetz" (h.letter127 5 s127f),
   b "stgb-127-1-2-2-g" s127g "Vergehen nach dem Waffengesetz" (h.letter127 6 s127g),
   b "stgb-127-1-2-2-h" s127h "Vergehen nach dem Sprengstoffgesetz" (h.letter127 7 s127h),
   b "stgb-127-1-2-2-i" s127i "Vergehen nach dem Ausgangsstoffgesetz" (h.letter127 8 s127i),
   b "stgb-127-1-2-2-j" s127j "Vergehen nach dem Kulturgutschutzgesetz" (h.letter127 9 s127j),
   b "stgb-127-1-2-2-k" s127k "Vergehen nach dem Markengesetz" (h.letter127 10 s127k),
   b "stgb-127-1-2-2-l" s127l "Vergehen nach dem Designgesetz" (h.letter127 11 s127l),
   b "stgb-127-2" s127p2 "Handelsplattform im Sinne der Vorschrift" (h.infra127 s127p2),
   b "stgb-127-3" s127p3 (t "Gewerbsmäßiges oder bandenmäßiges Betreiben" (span 6 120)) h.commercial127,
   b "stgb-127-4" s127p4 (t "Betreiben in Kenntnis des Verbrechenszwecks" (span 12 120)) h.knowing127,
   b "stgb-128-a" s128a "Bilden oder Befehligen einer bewaffneten Gruppe" (h.form128 s128a),
   b "stgb-128-b" s128b "Anschließen, Versorgen oder Unterstützen einer bewaffneten Gruppe" (h.join128 s128b),
   b "stgb-128-c" s128c (t "Bildung bewaffneter Gruppen" (upTo 24)) h.offence128,
   b "stgb-129-1-1" s129p1s1 (t "Gründen oder Mitgliedschaft in einer kriminellen Vereinigung" (upTo 60)) (h.found129 s129p1s1),
   b "stgb-129-1-2" s129p1s2 (t "Unterstützen oder Werben für eine kriminelle Vereinigung" (upTo 36)) (h.support129 s129p1s2),
   b "stgb-129-2" s129p2 "Vereinigung im Sinne der Vorschrift" (h.assoc129 s129p2),
   b "stgb-129-3" s129p3 "Absatz 1 ist nicht anzuwenden" (h.exclusion129 s129p3),
   b "stgb-129-3-1" s129p3n1 "Ausschluss bei nicht verbotener politischer Partei" (.all [h.assoc129 s129p3n1, h.party129 s129p3n1]),
   b "stgb-129-3-2" s129p3n2 "Ausschluss bei untergeordneter Bedeutung der Straftaten" (.all [h.assoc129 s129p3n2, h.minor129 s129p3n2]),
   b "stgb-129-3-3" s129p3n3 "Ausschluss bei Straftaten nach den §§ 84 bis 87" (.all [h.assoc129 s129p3n3, h.sec84129 s129p3n3]),
   b "stgb-129-4" s129p4 "Der Versuch der Gründung ist strafbar" (h.attempt129 s129p4),
   b "stgb-129-5-1" s129p5s1 (t "Besonders schwerer Fall" (span 6 60)) h.severe129,
   b "stgb-129-5-2" s129p5s2 "Regelbeispiel: Rädelsführer oder Hintermann" (h.rule129 s129p5s2),
   b "stgb-129-5-3" s129p5s3 (t "Katalogtaten des § 100b Abs. 2 StPO" (span 6 120)) h.catalogue129,
   b "stgb-129-6" s129p6 "Absehen von Strafe bei geringer Schuld möglich" h.dispense129,
   b "stgb-129-7" s129p7 "Milderung nach § 49 Abs. 2 oder Absehen von Strafe möglich" h.repent129,
   b "stgb-129-7-1" s129p7n1 "Freiwilliges und ernsthaftes Bemühen" (h.effort129 s129p7n1),
   b "stgb-129-7-2" s129p7n2 "Rechtzeitige Offenbarung des Wissens" (h.disclose129 s129p7n2),
   b "stgb-129-7-t" s129p7t "Keine Bestrafung, wenn das Ziel erreicht wird" h.spared129,
   b "stgb-129a-1-h" s129aA1h "Gründen einer Vereinigung" (.all [h.base129a s129aA1h, h.foundsA s129aA1h]),
   b "stgb-129a-1-1" s129aA1n1 "Zweck: Tötungsdelikte oder Völkerrechtsverbrechen" (h.cap129a s129aA1n1),
   b "stgb-129a-1-2" s129aA1n2 "Zweck: erpresserischer Menschenraub oder Geiselnahme" (f "Straftaten nach § 239a oder § 239b" h.pKidnap s129aA1n2),
   b "stgb-129a-1-t" s129aA1t (t "Gründen oder Mitgliedschaft in einer terroristischen Vereinigung" (span 12 120)) (h.crime1129a s129aA1t),
   b "stgb-129a-2-h" s129aA2h (t "Gründen einer Vereinigung für schwere Straftaten" (span 12 120)) (.all [h.base129a s129aA2h, h.serious129a s129aA2h, h.terror129a s129aA2h, h.foundsA s129aA2h]),
   b "stgb-129a-2-1" s129aA2n1 "Zweck: gefährliche oder schwere Körperverletzungen" (f "Gefährliche oder schwere Körperverletzungen" h.pBodily s129aA2n1),
   b "stgb-129a-2-2" s129aA2n2 "Zweck: Sachbeschädigung oder gemeingefährliche Straftaten" (f "Sachbeschädigung, Störung öffentlicher Betriebe oder gemeingefährliche Straftaten" h.pDamage s129aA2n2),
   b "stgb-129a-2-3" s129aA2n3 "Zweck: Umweltstraftaten" (f "Straftaten gegen die Umwelt nach § 330a" h.pEnvironment s129aA2n3),
   b "stgb-129a-2-4" s129aA2n4 "Zweck: Straftaten nach dem Kriegswaffenkontrollgesetz" (f "Straftaten nach dem Gesetz über die Kontrolle von Kriegswaffen" h.pWarWeapons s129aA2n4),
   b "stgb-129a-2-5" s129aA2n5 "Zweck: Straftaten nach dem Waffengesetz" (f "Straftaten nach dem Waffengesetz" h.pFirearms s129aA2n5),
   b "stgb-129a-2-6" s129aA2n6 "Zweck: Kern- und Strahlungsdelikte" (f "Straftaten nach § 310 oder § 328" h.pNuclear s129aA2n6),
   b "stgb-129a-2-m" s129aA2m (t "Mitgliedschaft in einer Vereinigung für schwere Straftaten" (span 12 120)) (.all [h.base129a s129aA2m, h.serious129a s129aA2m, h.terror129a s129aA2m, h.memberA s129aA2m]),
   b "stgb-129a-2-aim" s129aA2aim "Taten bestimmt, Bevölkerung einzuschüchtern oder Staat zu nötigen" (f "Tat bestimmt, die Bevölkerung einzuschüchtern, eine Behörde zu nötigen oder staatliche Grundstrukturen zu beseitigen oder erheblich zu beeinträchtigen" h.terrorAim s129aA2aim),
   b "stgb-129a-2-dmg" s129aA2dmg "Eignung, einen Staat erheblich zu schädigen" (f "Art der Begehung oder Auswirkungen können einen Staat oder eine internationale Organisation erheblich schädigen" h.stateDamage s129aA2dmg),
   b "stgb-129a-3" s129aA3 (t "Vereinigung zum Androhen von Straftaten" (span 6 60)) (h.crime3129a s129aA3),
   b "stgb-129a-4-1" s129aA4 (t "Rädelsführer in den Fällen der Absätze 1 und 2" (atLeast 36)) h.leader12,
   b "stgb-129a-4-2" s129aA4 (t "Rädelsführer im Fall des Absatzes 3" (span 12 120)) h.leader3,
   b "stgb-129a-5-1" s129aA5s1 (t "Unterstützen in den Fällen der Absätze 1 und 2" (span 6 120)) (h.support1129a s129aA5s1),
   b "stgb-129a-5-1b" s129aA5s1 (t "Unterstützen im Fall des Absatzes 3" (upTo 60)) (h.support3129a s129aA5s1),
   b "stgb-129a-5-2" s129aA5s2 "Der Versuch des Unterstützens ist strafbar" (h.attempt129a s129aA5s2),
   b "stgb-129a-5-3" s129aA5s3 (t "Werben um Mitglieder oder Unterstützer" (span 6 60)) (h.recruit129a s129aA5s3),
   b "stgb-129a-6" s129aA6 s!"Milderung nach § 49 Abs. 2 möglich: {(Mitigation.discretionary (span 12 120)).text}" h.mildMinor129a,
   b "stgb-129a-7" s129aA7 "Milderung oder Absehen von Strafe nach § 129 Abs. 7 möglich" h.repent129a,
   b "stgb-129a-8" s129aA8 "Aberkennung der Amtsfähigkeit und Wählbarkeit möglich" h.disqualify129a,
   b "stgb-129a-9" s129aA9 "Anordnung der Führungsaufsicht möglich" h.supervise129a,
   b "stgb-129b-1-1" s129bs1 "§§ 129 und 129a gelten auch für Vereinigungen im Ausland" h.covered129b,
   b "stgb-129b-1-2" s129bs2 "Vereinigungen außerhalb der Europäischen Union erfasst bei Inlandsbezug" h.domestic129b,
   b "stgb-129b-1-3" s129bs3 "Verfolgung nur mit Ermächtigung des Bundesministeriums der Justiz" h.prosecutable129b,
   b "stgb-129b-1-4" s129bs4 "Ermächtigung für den Einzelfall oder allgemein erteilt" h.scope129b,
   b "stgb-129b-1-5" s129bs5 "Ermächtigung kommt nach den Maßstäben des Satzes 5 in Betracht" h.criteria129b,
   b "stgb-129b-2" s129bp2 "Einziehung auch gegenüber Dritten nach § 74a" h.confiscate129b,
   b "stgb-130-1-h" s130p1h "Eignung zur Störung des öffentlichen Friedens" (h.peace130 s130p1h),
   b "stgb-130-1-1" s130p1n1 "Aufstacheln zum Hass oder Auffordern zu Gewalt- oder Willkürmaßnahmen" (h.incite130 s130p1n1),
   b "stgb-130-1-2" s130p1n2 "Angriff auf die Menschenwürde" (h.dignity130 s130p1n2),
   b "stgb-130-1-t" s130p1t (t "Volksverhetzung" (span 3 60)) h.offence130p1,
   b "stgb-130-2-h" s130p2h (t "Verbreiten von Hassinhalten" (upTo 36)) h.offence130p2,
   b "stgb-130-2-1" s130p2n1 "Verbreiten, Zugänglichmachen oder Anbieten an Minderjährige" (h.dist130 s130p2n1),
   b "stgb-130-2-1-a" s130p2n1a "Inhalt stachelt zum Hass auf" (h.hate130 s130p2n1a),
   b "stgb-130-2-1-b" s130p2n1b "Inhalt fordert zu Gewalt- oder Willkürmaßnahmen auf" (h.viol130 s130p2n1b),
   b "stgb-130-2-1-c" s130p2n1c "Inhalt greift die Menschenwürde an" (h.dign130 s130p2n1c),
   b "stgb-130-2-2" s130p2n2 "Herstellen oder Vorbereiten der Verwendung eines Hassinhalts" (h.prep130 s130p2n2),
   b "stgb-130-3" s130p3 (t "Billigen, Leugnen oder Verharmlosen nationalsozialistischen Völkermords" (upTo 60)) h.offence130p3,
   b "stgb-130-4" s130p4 (t "Verherrlichen der nationalsozialistischen Gewaltherrschaft" (upTo 36)) h.offence130p4,
   b "stgb-130-5" s130p5 (t "Billigen, Leugnen oder gröbliches Verharmlosen von Völkerrechtsverbrechen" (upTo 36)) h.offence130p5,
   b "stgb-130-6" s130p6 (t "Inhalte der Absätze 3 bis 5 nach Absatz 2" (upTo 36)) h.offence130p6,
   b "stgb-130-7" s130p7 "Der Versuch ist strafbar" h.attempt130p7,
   b "stgb-130-8" s130p8 "Sozialadäquanzklausel des § 86 Abs. 4 schließt die Strafbarkeit aus" h.exempt130,
   b "stgb-130a-1" s130aA1 (t "Verbreiten einer Anleitung zu Straftaten" (upTo 36)) h.offence130aA1,
   b "stgb-130a-2-h" s130aA2h (t "Ebenso strafbare Anleitungshandlungen" (upTo 36)) h.offence130aA2,
   b "stgb-130a-2-1" s130aA2n1 "Verbreiten eines als Anleitung geeigneten Inhalts" (.all [h.instr130a s130aA2n1, h.spread130a s130aA2n1]),
   b "stgb-130a-2-2" s130aA2n2 "Öffentliches Geben einer Anleitung" (h.public130a s130aA2n2),
   b "stgb-130a-2-t" s130aA2t "Zweck, die Bereitschaft anderer zu fördern oder zu wecken" (h.purpose130a s130aA2t),
   b "stgb-130a-3" s130aA3 "Sozialadäquanzklausel des § 86 Abs. 4 schließt die Strafbarkeit aus" h.exempt130a,
   b "stgb-131-h" s131h (t "Gewaltdarstellung" (upTo 12)) h.offence131,
   b "stgb-131-1-1" s131n1 "Inhalt schildert Gewalttätigkeiten verherrlichend oder die Menschenwürde verletzend" (h.violence131 s131n1),
   b "stgb-131-1-1-a" s131n1a "Verbreiten oder öffentlich zugänglich machen" (h.pubA131 s131n1a),
   b "stgb-131-1-1-b" s131n1b "Anbieten, Überlassen oder Zugänglichmachen an Minderjährige" (h.minB131 s131n1b),
   b "stgb-131-1-2" s131n2 "Herstellen oder Vorbereiten der Verwendung des Inhalts" (h.prep131 s131n2),
   b "stgb-131-2" s131s2 "Der Versuch ist strafbar" h.attempt131,
   b "stgb-131-3" s131p2 "Absatz 1 gilt nicht bei Berichterstattung über Zeitgeschehen oder Geschichte" h.reporting131,
   b "stgb-131-4-a" s131p3a "Sorgeberechtigte sind vom Verbot des Anbietens an Minderjährige ausgenommen" h.guardian131,
   b "stgb-131-4-b" s131p3b "Die Ausnahme entfällt bei gröblicher Verletzung der Erziehungspflicht" h.breach131,
   b "stgb-132-a" s132a "Befassen mit der Ausübung eines öffentlichen Amtes" h.assume132,
   b "stgb-132-b" s132b "Vornahme einer nur kraft Amtes zulässigen Handlung" h.act132,
   b "stgb-132-c" s132c (t "Amtsanmaßung" (upTo 24)) h.offence132]

namespace Examples

def data : Act := { actor := "Anna Meier", spreadsData := .yes, personalData := .yes, suitableDanger := .yes, dangerOther := .yes }
def shop : Act := { actor := "Bernd Kohl", operatesPlatform := .yes, infrastructure := .yes, platformPurpose := .yes, misdG := .yes }
def band : Act := { actor := "Carla Voss", unauthorised := .yes, armedGroup := .yes, forms := .yes }
def club : Act := { actor := "Dirk Wolf", foundsAssoc := .yes, longTerm := .yes, moreThanTwo := .yes, commonInterest := .yes, crimePurpose := .yes }
def cell : Act := { actor := "Eva Lang", foundsAssoc := .yes, longTerm := .yes, moreThanTwo := .yes, commonInterest := .yes, pHomicide := .yes }
def cellTwo : Act := { actor := "Finn Ruf", foundsAssoc := .yes, longTerm := .yes, moreThanTwo := .yes, commonInterest := .yes, pBodily := .yes, terrorAim := .yes, stateDamage := .yes }
def hate : Act := { actor := "Gisela Roth", suitablePeace := .yes, targetGroup := .yes, incitesHatred := .yes }
def hateText : Act := { actor := "Hugo Berg", targetGroup := .yes, contentHate := .yes, distributes := .yes }
def denial : Act := { actor := "Ida Lenz", nsGenocide := .yes, approvesNS := .yes, publicOrAssembly := .yes, suitablePeace := .yes }
def glory : Act := { actor := "Jan Krug", publicOrAssembly := .yes, glorifiesNS := .yes, victimDignity := .yes, peaceDisturbed := .yes }
def vstgb : Act := { actor := "Kira Dahl", vstgbAct := .yes, targetGroup := .yes, approvesVstgb := .yes, publicOrAssembly := .yes, suitableIncite := .yes, suitablePeace := .yes }
def manual : Act := { actor := "Lutz Hahn", contentInstruction := .yes, determinedToPromote := .yes, distributes := .yes }
def gore : Act := { actor := "Mia Berger", violenceContent := .yes, glorifying := .yes, distributes := .yes }
def poser : Act := { actor := "Nils Arnold", unauthorised := .yes, assumesOffice := .yes }

theorem data_and_platform_offences_need_every_element :
    data.open126a.established ∧ ({ data with dataNotAccessible := .yes } : Act).closed126a.established ∧
    ({ data with socialAdequacy := .yes } : Act).exempt126a.established ∧
    shop.offence127.established ∧ ({ shop with commercial := .yes } : Act).commercial127.established ∧
    ({ shop with misdG := .no, purposeFelonies := .yes, knowsFelonyPurpose := .yes } : Act).knowing127.established ∧
    (({ data with spreadsData := .no } : Act).open126a).established false ∧
    (({ data with suitableDanger := .no } : Act).open126a).established false ∧
    (({ data with dangerOther := .no } : Act).open126a).established false ∧
    (({ data with socialAdequacy := .yes } : Act).open126a).established false ∧
    (({ data with dataNotAccessible := .yes } : Act).open126a).established false ∧
    (({ shop with infrastructure := .no } : Act).offence127).established false ∧
    (({ shop with misdG := .no } : Act).offence127).established false ∧
    (({ shop with heavierProvision := .yes } : Act).offence127).established false ∧
    (({ shop with platformPurpose := .no } : Act).offence127).established false ∧
    shop.commercial127.established false ∧
    ({ shop with knowsFelonyPurpose := .yes } : Act).knowing127.established false := by
  decide +kernel

theorem armed_groups_and_criminal_associations_need_structure_purpose_and_no_exclusion :
    band.offence128.established ∧ ({ band with forms := .no, supplies := .yes } : Act).offence128.established ∧
    club.found129E.established ∧ ({ club with foundsAssoc := .no, supportsAssoc := .yes } : Act).support129E.established ∧
    ({ club with attempted := .yes } : Act).attempt129E.established ∧
    ({ club with party := .yes } : Act).exclusion129E.established ∧
    (({ band with unauthorised := .no } : Act).offence128).established false ∧
    (({ band with armedGroup := .no } : Act).offence128).established false ∧
    (({ band with forms := .no } : Act).offence128).established false ∧
    (({ club with moreThanTwo := .no } : Act).found129E).established false ∧
    (({ club with longTerm := .no } : Act).found129E).established false ∧
    (({ club with crimePurpose := .no } : Act).found129E).established false ∧
    (({ club with party := .yes } : Act).found129E).established false ∧
    (({ club with minorPurpose := .yes } : Act).found129E).established false ∧
    (({ club with sec84to87 := .yes } : Act).found129E).established false ∧
    club.support129E.established false ∧
    club.exclusion129E.established false := by
  decide +kernel

theorem association_sanctions_follow_ringleaders_minor_guilt_and_repentance :
    ({ club with ringleader := .yes } : Act).severe129.established ∧
    ({ club with severeCase := .yes } : Act).severe129.established ∧
    ({ club with serious100b := .yes } : Act).catalogue129.established ∧
    ({ club with minorGuilt := .yes } : Act).dispense129.established ∧
    ({ club with effortPrevent := .yes } : Act).repent129.established ∧
    ({ club with effortPrevent := .yes, goalReached := .yes } : Act).spared129.established ∧
    ({ club with disclosesInTime := .yes } : Act).repent129.established ∧
    club.severe129.established false ∧
    ({ club with ringleader := .yes, rebutted := .yes } : Act).severe129.established false ∧
    ({ club with ringleader := .yes, party := .yes } : Act).severe129.established false ∧
    club.catalogue129.established false ∧
    club.dispense129.established false ∧
    ({ club with minorGuilt := .yes, crimePurpose := .no } : Act).dispense129.established false ∧
    club.repent129.established false ∧
    ({ club with disclosesInTime := .yes } : Act).spared129.established false ∧
    ({ club with effortPrevent := .yes } : Act).spared129.established false := by
  decide +kernel

theorem terrorist_associations_need_listed_purpose_aim_and_state_damage :
    cell.crime1129aE.established ∧ cellTwo.crime2129aE.established ∧
    ({ cell with foundsAssoc := .no, memberAssoc := .yes } : Act).crime1129aE.established ∧
    ({ cellTwo with foundsAssoc := .no, memberAssoc := .yes } : Act).crime2129aE.established ∧
    ({ cell with pHomicide := .no, pThreat := .yes } : Act).crime3129aE.established ∧
    (({ cell with pHomicide := .no } : Act).crime1129aE).established false ∧
    (({ cell with moreThanTwo := .no } : Act).crime1129aE).established false ∧
    (({ cell with foundsAssoc := .no } : Act).crime1129aE).established false ∧
    (({ cellTwo with terrorAim := .no } : Act).crime2129aE).established false ∧
    (({ cellTwo with stateDamage := .no } : Act).crime2129aE).established false ∧
    (({ cellTwo with pBodily := .no } : Act).crime2129aE).established false ∧
    cell.crime3129aE.established false ∧
    cellTwo.crime1129aE.established false := by
  decide +kernel

theorem terrorist_consequences_and_foreign_associations_need_each_link :
    ({ cell with ringleader := .yes } : Act).leader12.established ∧
    ({ cell with pHomicide := .no, pThreat := .yes, ringleader := .yes } : Act).leader3.established ∧
    ({ cell with foundsAssoc := .no, supportsAssoc := .yes } : Act).support1129aE.established ∧
    ({ cell with foundsAssoc := .no, attempted := .yes } : Act).attempt129aE.established ∧
    ({ cell with foundsAssoc := .no, recruitsAssoc := .yes } : Act).recruit129aE.established ∧
    ({ cell with minorGuilt := .yes } : Act).mildMinor129a.established ∧
    ({ cell with sentenceMonths := 6 } : Act).disqualify129a.established ∧
    cell.supervise129a.established ∧
    ({ cell with foreignAssoc := .yes, offenderGerman := .yes, authorised := .yes, authIndividual := .yes } : Act).prosecutable129b.established ∧
    ({ cell with foreignAssoc := .yes, euAssoc := .yes } : Act).covered129b.established ∧
    ({ cell with foreignAssoc := .yes, thirdParty74a := .yes } : Act).confiscate129b.established ∧
    ({ cell with foundsAssoc := .no, supportsAssoc := .yes, pHomicide := .no } : Act).support1129aE.established false ∧
    cell.leader12.established false ∧
    cell.mildMinor129a.established false ∧
    ({ cell with sentenceMonths := 5 } : Act).disqualify129a.established false ∧
    ({ cell with foreignAssoc := .yes, authorised := .yes } : Act).prosecutable129b.established false ∧
    ({ cell with foreignAssoc := .yes, offenderGerman := .yes } : Act).prosecutable129b.established false ∧
    ({ cell with foreignAssoc := .yes, euAssoc := .yes, offenderGerman := .yes } : Act).domestic129b.established false ∧
    ({ cell with offenderGerman := .yes } : Act).domestic129b.established false := by
  decide +kernel

theorem incitement_needs_peace_disturbance_group_target_and_no_social_adequacy :
    hate.offence130p1.established ∧ ({ hate with incitesHatred := .no, attacksDignity := .yes } : Act).offence130p1.established ∧
    hateText.offence130p2.established ∧
    ({ hateText with contentHate := .no, contentDignity := .yes } : Act).offence130p2.established ∧
    ({ hateText with distributes := .no, prepares := .yes, purposeUse := .yes } : Act).offence130p2.established ∧
    (({ hate with suitablePeace := .no } : Act).offence130p1).established false ∧
    (({ hate with targetGroup := .no } : Act).offence130p1).established false ∧
    (({ hate with incitesHatred := .no } : Act).offence130p1).established false ∧
    (({ hateText with targetGroup := .no } : Act).offence130p2).established false ∧
    (({ hateText with distributes := .no } : Act).offence130p2).established false ∧
    (({ hateText with socialAdequacy := .yes } : Act).offence130p2).established false ∧
    ({ hateText with socialAdequacy := .yes } : Act).exempt130.established ∧
    ({ hate with socialAdequacy := .yes } : Act).exempt130.established false := by
  decide +kernel

theorem denial_glorification_and_content_extension_need_context_and_no_social_adequacy :
    denial.offence130p3.established ∧ glory.offence130p4.established ∧ vstgb.offence130p5.established ∧
    ({ hateText with contentOfAbs345 := .yes, contentHate := .no } : Act).offence130p6.established ∧
    ({ hateText with attempted := .yes, distributes := .no } : Act).attempt130p7.established ∧
    (({ denial with suitablePeace := .no } : Act).offence130p3).established false ∧
    (({ denial with publicOrAssembly := .no } : Act).offence130p3).established false ∧
    (({ denial with nsGenocide := .no } : Act).offence130p3).established false ∧
    (({ denial with socialAdequacy := .yes } : Act).offence130p3).established false ∧
    (({ glory with peaceDisturbed := .no } : Act).offence130p4).established false ∧
    (({ glory with victimDignity := .no } : Act).offence130p4).established false ∧
    (({ vstgb with suitableIncite := .no } : Act).offence130p5).established false ∧
    (({ vstgb with targetGroup := .no } : Act).offence130p5).established false ∧
    ({ hateText with contentOfAbs345 := .yes, contentHate := .no, distributes := .no } : Act).offence130p6.established false := by
  decide +kernel

theorem instructions_violence_content_and_office_usurpation_need_each_element :
    manual.offence130aA1.established ∧ ({ manual with distributes := .no, publicInstruction := .yes, purposeToPromote := .yes } : Act).offence130aA2.established ∧
    ({ manual with socialAdequacy := .yes } : Act).exempt130a.established ∧
    gore.offence131.established ∧ ({ gore with distributes := .no, offersMinor := .yes } : Act).offence131.established ∧
    ({ gore with attempted := .yes } : Act).attempt131.established ∧
    ({ gore with reportingHistory := .yes } : Act).reporting131.established ∧
    ({ gore with distributes := .no, offersMinor := .yes, guardianActs := .yes } : Act).guardian131.established ∧
    ({ gore with distributes := .no, offersMinor := .yes, guardianActs := .yes, dutyBreach := .yes } : Act).breach131.established ∧
    poser.offence132.established ∧ ({ poser with assumesOffice := .no, actsOfficeOnly := .yes } : Act).act132.established ∧
    (({ manual with determinedToPromote := .no } : Act).offence130aA1).established false ∧
    (({ manual with socialAdequacy := .yes } : Act).offence130aA1).established false ∧
    (({ manual with distributes := .no, publicInstruction := .yes } : Act).offence130aA2).established false ∧
    (({ gore with glorifying := .no } : Act).offence131).established false ∧
    (({ gore with reportingHistory := .yes } : Act).offence131).established false ∧
    (({ gore with distributes := .no, offersMinor := .yes, guardianActs := .yes } : Act).offence131).established false ∧
    (({ poser with unauthorised := .no } : Act).offence132).established false ∧
    (({ poser with assumesOffice := .no } : Act).offence132).established false := by
  decide +kernel

private def demo (id description : String) (h : Act) : PackageCase :=
  ⟨"stgb-" ++ id, description, h.findings, none, [],
    ["Vorsatz, Rechtswidrigkeit, Eignung zur Störung des öffentlichen Friedens, Eignung der Darstellung und der Daten, Zieltaten und Katalogtaten, Waffen- und Gefährdungslage, Beteiligungsform, Rädelsführerschaft, minder schwere und besonders schwere Fälle, Erlaubnis und Ermächtigung, die verhängte Strafe sowie die Voraussetzungen der Einziehung sind festgestellt."]⟩

def cases : List PackageCase := [
  demo "126a-open" "Der Täter stellt die Anschrift einer Journalistin öffentlich ins Netz, damit andere sie angreifen." data,
  demo "126a-closed" "Die verbreiteten Daten waren nicht allgemein zugänglich." { data with dataNotAccessible := .yes },
  demo "126a-felony" "Die Veröffentlichung setzt die Betroffene der Gefahr eines Verbrechens aus." { data with dangerOther := .no, dangerFelony := .yes },
  demo "126a-journalism" "Die Daten werden im Rahmen einer Berichterstattung verbreitet." { data with socialAdequacy := .yes },
  demo "126a-unsuitable" "Die Veröffentlichung ist nach den Umständen nicht geeignet, eine Gefahr herbeizuführen." { data with suitableDanger := .no },
  demo "126a-no-danger" "Es droht keine der genannten Taten." { data with dangerOther := .no },
  demo "127-weapons" "Der Betreiber eines Darknet-Markts bietet Waffen und Munition an." shop,
  demo "127-commercial" "Der Betreiber handelt gewerbsmäßig." { shop with commercial := .yes },
  demo "127-felony-purpose" "Der Betreiber weiß, dass die Plattform Verbrechen ermöglichen soll." { shop with misdG := .no, purposeFelonies := .yes, knowsFelonyPurpose := .yes },
  demo "127-heavier" "Die Tat ist in anderen Vorschriften mit schwererer Strafe bedroht." { shop with heavierProvision := .yes },
  demo "127-no-listed-offence" "Auf der Plattform werden nur Taten außerhalb des Katalogs gefördert." { shop with misdG := .no },
  demo "127-no-infrastructure" "Es besteht keine virtuelle Infrastruktur zum Anbieten oder Austauschen." { shop with infrastructure := .no },
  demo "127-drugs" "Auf der Plattform werden Betäubungsmittel gehandelt." { shop with misdG := .no, misdC := .yes },
  demo "127-medicines" "Auf der Plattform werden verbotene Arzneimittel gehandelt." { shop with misdG := .no, misdF := .yes },
  demo "127-explosives" "Auf der Plattform werden Sprengstoffe angeboten." { shop with misdG := .no, misdH := .yes },
  demo "127-trademarks" "Auf der Plattform werden gefälschte Markenwaren angeboten." { shop with misdG := .no, misdK := .yes },
  demo "127-others" "Die Plattform fördert Taten nach Katalogtaten in den übrigen Buchstaben." { shop with misdG := .no, misdA := .yes, misdB := .yes, misdD := .yes, misdE := .yes, misdI := .yes, misdJ := .yes, misdL := .yes },
  demo "128-form" "Der Täter bildet unbefugt eine Gruppe, die über Waffen verfügt." band,
  demo "128-command" "Der Täter befehligt unbefugt die bewaffnete Gruppe." { band with forms := .no, commands := .yes },
  demo "128-join" "Der Täter schließt sich der bewaffneten Gruppe an." { band with forms := .no, joins := .yes },
  demo "128-supply" "Der Täter versorgt die bewaffnete Gruppe mit Waffen und Geld." { band with forms := .no, supplies := .yes },
  demo "128-support" "Der Täter unterstützt die bewaffnete Gruppe sonst." { band with forms := .no, supportsGroup := .yes },
  demo "128-authorised" "Die Gruppe wird befugt gebildet." { band with unauthorised := .no },
  demo "128-unarmed" "Die Gruppe verfügt über keine Waffen oder gefährlichen Werkzeuge." { band with armedGroup := .no },
  demo "129-found" "Der Täter gründet eine Vereinigung von vier Personen, die Einbrüche begehen will." club,
  demo "129-member" "Der Täter beteiligt sich als Mitglied an der Einbrecherbande." { club with foundsAssoc := .no, memberAssoc := .yes },
  demo "129-support" "Der Täter unterstützt die Vereinigung." { club with foundsAssoc := .no, supportsAssoc := .yes },
  demo "129-recruit" "Der Täter wirbt um Mitglieder für die Vereinigung." { club with foundsAssoc := .no, recruitsAssoc := .yes },
  demo "129-attempt" "Der Täter setzt zur Gründung an, die Vereinigung entsteht nicht." { club with foundsAssoc := .no, attempted := .yes },
  demo "129-party" "Die Vereinigung ist eine nicht verbotene politische Partei." { club with party := .yes },
  demo "129-minor-purpose" "Straftaten sind nur ein Nebenzweck der Vereinigung." { club with minorPurpose := .yes },
  demo "129-sec-84" "Die Straftaten betreffen nur die §§ 84 bis 87." { club with sec84to87 := .yes },
  demo "129-two-persons" "Es sind nur zwei Personen beteiligt." { club with moreThanTwo := .no },
  demo "129-ringleader" "Der Täter ist Rädelsführer der Vereinigung." { club with ringleader := .yes },
  demo "129-ringleader-rebutted" "Der Rädelsführer hat die Vereinigung nur kurz geführt, die Regelwirkung ist widerlegt." { club with ringleader := .yes, rebutted := .yes },
  demo "129-severe" "Der Fall ist nach Gesamtwürdigung besonders schwer." { club with severeCase := .yes },
  demo "129-catalogue" "Die Vereinigung will Katalogtaten des § 100b StPO begehen." { club with serious100b := .yes },
  demo "129-minor-guilt" "Die Schuld des Mitglieds ist gering und seine Mitwirkung untergeordnet." { club with foundsAssoc := .no, memberAssoc := .yes, minorGuilt := .yes },
  demo "129-effort" "Der Täter bemüht sich ernsthaft und freiwillig, die Vereinigung zu verhindern." { club with effortPrevent := .yes },
  demo "129-effort-success" "Der Täter erreicht sein Ziel, die Vereinigung löst sich auf." { club with effortPrevent := .yes, goalReached := .yes },
  demo "129-disclosure" "Der Täter offenbart sein Wissen rechtzeitig einer Dienststelle." { club with disclosesInTime := .yes },
  demo "129a-found" "Der Täter gründet eine Vereinigung, die Morde begehen will." cell,
  demo "129a-member" "Der Täter beteiligt sich als Mitglied an der Vereinigung." { cell with foundsAssoc := .no, memberAssoc := .yes },
  demo "129a-kidnap" "Die Vereinigung bezweckt Geiselnahmen." { cell with pHomicide := .no, pKidnap := .yes },
  demo "129a-serious" "Die Vereinigung will Anschläge begehen, die die Bevölkerung einschüchtern und einen Staat erheblich schädigen können." cellTwo,
  demo "129a-serious-member" "Der Täter ist Mitglied der Vereinigung für Anschläge." { cellTwo with foundsAssoc := .no, memberAssoc := .yes },
  demo "129a-damage" "Die Vereinigung will Brandanschläge begehen und die Bevölkerung einschüchtern." { cellTwo with pBodily := .no, pDamage := .yes },
  demo "129a-environment" "Die Vereinigung will Umweltstraftaten begehen." { cellTwo with pBodily := .no, pEnvironment := .yes },
  demo "129a-war-weapons" "Die Vereinigung will Straftaten nach dem Kriegswaffenkontrollgesetz begehen." { cellTwo with pBodily := .no, pWarWeapons := .yes },
  demo "129a-firearms" "Die Vereinigung will Straftaten nach dem Waffengesetz begehen." { cellTwo with pBodily := .no, pFirearms := .yes },
  demo "129a-nuclear" "Die Vereinigung will Explosions- und Kerntechnikdelikte begehen." { cellTwo with pBodily := .no, pNuclear := .yes },
  demo "129a-no-aim" "Es fehlt die Bestimmung, die Bevölkerung einzuschüchtern oder den Staat zu nötigen." { cellTwo with terrorAim := .no },
  demo "129a-no-damage" "Die Taten können keinen Staat erheblich schädigen." { cellTwo with stateDamage := .no },
  demo "129a-no-purpose" "Die Vereinigung verfolgt keinen der aufgeführten Zwecke." { cell with pHomicide := .no },
  demo "129a-threat" "Die Vereinigung bezweckt, die genannten Straftaten anzudrohen." { cell with pHomicide := .no, pThreat := .yes },
  demo "129a-ringleader" "Der Täter ist Rädelsführer der terroristischen Vereinigung." { cell with ringleader := .yes },
  demo "129a-ringleader-threat" "Der Täter ist Rädelsführer einer Vereinigung zum Androhen von Straftaten." { cell with pHomicide := .no, pThreat := .yes, ringleader := .yes },
  demo "129a-support" "Der Täter unterstützt die terroristische Vereinigung." { cell with foundsAssoc := .no, supportsAssoc := .yes },
  demo "129a-support-threat" "Der Täter unterstützt eine Vereinigung zum Androhen von Straftaten." { cell with pHomicide := .no, pThreat := .yes, foundsAssoc := .no, supportsAssoc := .yes },
  demo "129a-attempt-support" "Der Täter setzt zum Unterstützen an." { cell with foundsAssoc := .no, attempted := .yes },
  demo "129a-recruit" "Der Täter wirbt um Mitglieder für die terroristische Vereinigung." { cell with foundsAssoc := .no, recruitsAssoc := .yes },
  demo "129a-minor" "Die Schuld des Mitglieds ist gering." { cell with minorGuilt := .yes },
  demo "129a-repentance" "Der Täter bemüht sich ernsthaft, die Vereinigung zu verhindern." { cell with effortPrevent := .yes },
  demo "129a-sentence" "Das Mitglied wird zu sechs Monaten Freiheitsstrafe verurteilt." { cell with sentenceMonths := 6 },
  demo "129a-short-sentence" "Das Mitglied wird zu fünf Monaten Freiheitsstrafe verurteilt." { cell with sentenceMonths := 5 },
  demo "129b-german" "Ein Deutscher gründet eine Vereinigung im Ausland und die Ermächtigung wird für den Einzelfall erteilt." { cell with foreignAssoc := .yes, offenderGerman := .yes, authorised := .yes, authIndividual := .yes },
  demo "129b-general" "Die Ermächtigung wird für künftige Taten bezüglich der Vereinigung allgemein erteilt." { cell with foreignAssoc := .yes, offenderGerman := .yes, authorised := .yes, authGeneral := .yes },
  demo "129b-eu" "Die Vereinigung hat ihren Sitz in einem anderen Mitgliedstaat der Europäischen Union." { cell with foreignAssoc := .yes, euAssoc := .yes },
  demo "129b-no-link" "Die Vereinigung außerhalb der Europäischen Union hat keinen Inlandsbezug." { cell with foreignAssoc := .yes, authorised := .yes },
  demo "129b-no-authorisation" "Es fehlt die Ermächtigung des Bundesministeriums der Justiz." { cell with foreignAssoc := .yes, offenderGerman := .yes },
  demo "129b-criteria" "Die Vereinigung richtet sich gegen die Grundwerte und ist verwerflich." { cell with foreignAssoc := .yes, victimGerman := .yes, valuesBreach := .yes, reprehensible := .yes },
  demo "129b-confiscate" "Die Einziehung gegenüber Dritten nach § 74a kommt in Betracht." { cell with foreignAssoc := .yes, euAssoc := .yes, thirdParty74a := .yes },
  demo "130-incite" "Der Täter hetzt öffentlich gegen eine ethnische Gruppe." hate,
  demo "130-violence" "Der Täter fordert zu Gewaltmaßnahmen gegen eine religiöse Gruppe auf." { hate with incitesHatred := .no, callsViolence := .yes },
  demo "130-dignity" "Der Täter beschimpft Angehörige einer Gruppe und greift ihre Menschenwürde an." { hate with incitesHatred := .no, attacksDignity := .yes },
  demo "130-no-peace" "Die Äußerung ist nicht geeignet, den öffentlichen Frieden zu stören." { hate with suitablePeace := .no },
  demo "130-no-group" "Die Äußerung richtet sich nicht gegen eine geschützte Gruppe." { hate with targetGroup := .no },
  demo "130-hate-content" "Der Täter verbreitet einen Inhalt, der zum Hass gegen eine Gruppe aufstachelt." hateText,
  demo "130-violence-content" "Der Täter verbreitet einen Inhalt, der zu Gewalt gegen eine Gruppe auffordert." { hateText with contentHate := .no, contentViolence := .yes },
  demo "130-dignity-content" "Der Täter verbreitet einen Inhalt, der die Menschenwürde einer Gruppe angreift." { hateText with contentHate := .no, contentDignity := .yes },
  demo "130-minor" "Der Täter überlässt einer Person unter achtzehn Jahren einen Hassinhalt." { hateText with distributes := .no, offersMinor := .yes },
  demo "130-prepare" "Der Täter stellt Hassinhalte her, um sie zu verbreiten." { hateText with distributes := .no, prepares := .yes, purposeUse := .yes },
  demo "130-art" "Der Inhalt dient der Kunst und der Wissenschaft." { hateText with socialAdequacy := .yes },
  demo "130-attempt" "Der Täter setzt zum Verbreiten des Inhalts an." { hateText with attempted := .yes, distributes := .no },
  demo "130-extended-content" "Der Täter verbreitet einen Inhalt, der den nationalsozialistischen Völkermord billigt." { hateText with contentOfAbs345 := .yes, contentHate := .no },
  demo "130-denial" "Der Täter leugnet öffentlich den nationalsozialistischen Völkermord." denial,
  demo "130-denial-history" "Der Täter leugnet den Völkermord in einem historischen Vortrag, der ihm Wissenschaft dient." { denial with socialAdequacy := .yes },
  demo "130-denial-unsuitable" "Die Leugnung ist nicht geeignet, den öffentlichen Frieden zu stören." { denial with suitablePeace := .no },
  demo "130-glorify" "Der Täter verherrlicht öffentlich die nationalsozialistische Gewaltherrschaft und stört den Frieden." glory,
  demo "130-glorify-no-disturbance" "Der öffentliche Friede wird nicht gestört." { glory with peaceDisturbed := .no },
  demo "130-international" "Der Täter leugnet öffentlich einen Völkermord gegen eine Gruppe." vstgb,
  demo "130-international-unsuitable" "Die Äußerung ist nicht geeignet, zu Hass aufzustacheln." { vstgb with suitableIncite := .no },
  demo "130a-spread" "Der Täter verbreitet eine Anleitung zu einem Mord und will damit Nachahmer wecken." manual,
  demo "130a-public" "Der Täter gibt öffentlich eine Anleitung zum Bau einer Bombe, um andere zu Taten zu bewegen." { manual with distributes := .no, publicInstruction := .yes, purposeToPromote := .yes },
  demo "130a-spread-purpose" "Der Täter verbreitet eine Anleitung, um die Bereitschaft anderer zu wecken." { manual with determinedToPromote := .no, purposeToPromote := .yes },
  demo "130a-teaching" "Die Anleitung dient der Lehre und Forschung." { manual with socialAdequacy := .yes },
  demo "130a-no-determination" "Der Inhalt ist nicht dazu bestimmt, die Bereitschaft anderer zu wecken." { manual with determinedToPromote := .no },
  demo "131-distribute" "Der Täter verbreitet ein Video, das grausame Gewalt verherrlicht." gore,
  demo "131-minor" "Der Täter überlässt einem Fünfzehnjährigen ein Gewaltvideo." { gore with distributes := .no, offersMinor := .yes },
  demo "131-prepare" "Der Täter stellt das Gewaltvideo her, um es zu verbreiten." { gore with distributes := .no, prepares := .yes, purposeUse := .yes },
  demo "131-attempt" "Der Täter setzt zum Verbreiten des Videos an." { gore with attempted := .yes },
  demo "131-news" "Das Video dient der Berichterstattung über das Zeitgeschehen." { gore with reportingHistory := .yes },
  demo "131-parent" "Der Vater überlässt seinem Kind das Video." { gore with distributes := .no, offersMinor := .yes, guardianActs := .yes },
  demo "131-parent-breach" "Der Vater verletzt dabei gröblich seine Erziehungspflicht." { gore with distributes := .no, offersMinor := .yes, guardianActs := .yes, dutyBreach := .yes },
  demo "131-neutral" "Die Darstellung verherrlicht oder verletzt die Menschenwürde nicht." { gore with glorifying := .no },
  demo "132-assume" "Ein Unbefugter gibt sich als Polizeibeamter aus und nimmt Aufgaben des Amtes wahr." poser,
  demo "132-act" "Ein Unbefugter nimmt eine Pfändung vor, die nur ein Gerichtsvollzieher vornehmen darf." { poser with assumesOffice := .no, actsOfficeOnly := .yes },
  demo "132-authorised" "Der Handelnde ist befugt." { poser with unauthorised := .no },
  demo "132-no-act" "Es liegt keine amtsbezogene Handlung vor." { poser with assumesOffice := .no }
]

end Examples

def package : Package := ⟨"public-order-two",
  "Straftaten gegen die öffentliche Ordnung nach §§ 126a bis 132 StGB",
  Examples.cases⟩

end GermanLegalLean.StGB.PublicOrderTwo
