import GermanLegalLean.Statutes.StGB.Mitigation

namespace GermanLegalLean.StGB.StateProtectionTwo

open BGB (Branch Package PackageCase)
open Mitigation (Range)

-- § 87
abbrev s87H := "stgb.87.1.1.following-a-foreign-sabotage-order"
abbrev s87n1 := "stgb.87.1.1.1.standing-ready-to-commit-sabotage"
abbrev s87n2 := "stgb.87.1.1.2.scouting-sabotage-objects"
abbrev s87n3 := "stgb.87.1.1.3.handling-sabotage-means"
abbrev s87n4 := "stgb.87.1.1.4.setting-up-depots-or-bases"
abbrev s87n5 := "stgb.87.1.1.5.training-for-sabotage"
abbrev s87n6 := "stgb.87.1.1.6.connecting-agent-and-principal"
abbrev s87E := "stgb.87.1.1.acting-for-efforts-against-the-state"
abbrev s87T := "stgb.87.1.1.punishment-for-sabotage-agency"
abbrev s87A2H := "stgb.87.2.1.sabotage-acts-defined"
abbrev s87A2n1 := "stgb.87.2.1.1.acts-fulfilling-listed-offences"
abbrev s87A2n2 := "stgb.87.2.1.2.disrupting-an-important-enterprise"
abbrev s87A3 := "stgb.87.3.1.waiver-for-giving-up-and-disclosure"
-- § 87a
abbrev s87aH := "stgb.87a.1.1.following-a-state-mandate-by-a-domestic-offence"
abbrev s87aS := "stgb.87a.1.1.subsidiary-to-heavier-penalties"
abbrev s87aT := "stgb.87a.1.1.punishment-for-foreign-influence-agency"
abbrev s87aA2 := "stgb.87a.2.1.giving-such-a-mandate"
-- § 88
abbrev s88H := "stgb.88.1.1.causing-disruption-as-leader-or-individual"
abbrev s88n1 := "stgb.88.1.1.1.postal-and-public-transport"
abbrev s88n2 := "stgb.88.1.1.2.public-telecommunications"
abbrev s88n3 := "stgb.88.1.1.3.public-supply"
abbrev s88n4 := "stgb.88.1.1.4.public-security-facilities"
abbrev s88O := "stgb.88.1.1.putting-out-of-operation-or-diverting-from-purpose"
abbrev s88E := "stgb.88.1.1.acting-for-efforts-against-the-state"
abbrev s88T := "stgb.88.1.1.punishment-for-constitutional-sabotage"
abbrev s88A2 := "stgb.88.2.1.attempt-is-punishable"
-- § 89
abbrev s89H := "stgb.89.1.1.systematically-influencing-security-forces"
abbrev s89U := "stgb.89.1.1.undermining-readiness-to-protect-the-state"
abbrev s89E := "stgb.89.1.1.acting-for-efforts-against-the-state"
abbrev s89T := "stgb.89.1.1.punishment-for-influencing-security-forces"
abbrev s89A2 := "stgb.89.2.1.attempt-is-punishable"
abbrev s89A3 := "stgb.89.3.1.waiver-of-punishment-for-minor-guilt"
-- § 89a
abbrev s89aH := "stgb.89a.1.1.preparing-a-terrorist-offence"
abbrev s89aI := "stgb.89a.1.1.intent-to-commit-or-contribute"
abbrev s89aT := "stgb.89a.1.1.punishment-for-preparing-a-terrorist-offence"
abbrev s89aS2 := "stgb.89a.1.2.terrorist-purpose-and-capacity-to-harm-a-state"
abbrev s89aA2 := "stgb.89a.2.1.limited-to-listed-preparatory-acts"
abbrev s89aN1 := "stgb.89a.2.1.1.instructing-or-being-instructed"
abbrev s89aN2 := "stgb.89a.2.1.2.producing-or-obtaining-weapons-and-substances"
abbrev s89aN3 := "stgb.89a.2.1.3.obtaining-essential-materials"
abbrev s89aN4 := "stgb.89a.2.1.4.leaving-germany-for-a-terrorist-purpose"
abbrev s89aN5 := "stgb.89a.2.1.5.entering-germany-for-a-terrorist-purpose"
abbrev s89aA5 := "stgb.89a.5.1.less-serious-cases-three-months-to-five-years"
abbrev s89aA7a := "stgb.89a.7.1.abandoning-preparation-and-averting-the-danger"
abbrev s89aA7b := "stgb.89a.7.2.serious-effort-when-the-result-occurs-without-help"
abbrev s89aA8 := "stgb.89a.8.1.threatening-a-terrorist-offence"
-- § 89b
abbrev s89bH := "stgb.89b.1.1.establishing-relations-to-be-instructed"
abbrev s89bT := "stgb.89b.1.1.punishment-for-relations-with-a-terrorist-association"
abbrev s89bA2 := "stgb.89b.2.1.exclusion-for-lawful-professional-duties"
abbrev s89bA5 := "stgb.89b.5.1.waiver-of-punishment-for-minor-guilt"
-- § 89c
abbrev s89cH := "stgb.89c.1.1.providing-assets-for-a-terrorist-offence"
abbrev s89cT := "stgb.89c.1.1.punishment-for-terrorist-financing"
abbrev s89cS2 := "stgb.89c.1.2.providing-assets-to-commit-the-offence-oneself"
-- § 90
abbrev s90H := "stgb.90.1.1.insulting-the-federal-president-publicly"
abbrev s90T := "stgb.90.1.1.punishment-for-insulting-the-federal-president"
abbrev s90A2 := "stgb.90.2.1.discretionary-mitigation-in-less-serious-cases"
abbrev s90A3T := "stgb.90.3.1.punishment-six-months-to-five-years"
abbrev s90A3V := "stgb.90.3.1.the-act-is-a-slander"
abbrev s90A3E := "stgb.90.3.1.acting-for-efforts-against-the-state"
abbrev s90A4 := "stgb.90.4.1.prosecution-only-with-authorisation"
-- § 90a
abbrev s90aH := "stgb.90a.1.1.insulting-publicly-or-in-an-assembly"
abbrev s90an1 := "stgb.90a.1.1.1.abusing-the-state-or-its-constitutional-order"
abbrev s90an2 := "stgb.90a.1.1.2.insulting-colours-flag-coat-of-arms-or-anthem"
abbrev s90aT := "stgb.90a.1.1.punishment-for-insulting-the-state"
abbrev s90aA2 := "stgb.90a.2.1.removing-or-damaging-a-flag-or-emblem"
abbrev s90aA2S2 := "stgb.90a.2.2.attempt-is-punishable"
abbrev s90aA3 := "stgb.90a.3.1.punishment-up-to-five-years-for-efforts-against-the-state"
-- § 90b
abbrev s90bH := "stgb.90b.1.1.insulting-a-constitutional-body-publicly"
abbrev s90bE := "stgb.90b.1.1.acting-for-efforts-against-the-state"
abbrev s90bT := "stgb.90b.1.1.punishment-for-insulting-a-constitutional-body"
abbrev s90bA2 := "stgb.90b.2.1.prosecution-only-with-authorisation"
-- § 90c
abbrev s90cH := "stgb.90c.1.1.insulting-the-flag-or-anthem-of-the-union"
abbrev s90cT := "stgb.90c.1.1.punishment-for-insulting-union-symbols"
abbrev s90cA2 := "stgb.90c.2.1.removing-or-damaging-a-union-flag"
abbrev s90cA2S2 := "stgb.90c.2.2.attempt-is-punishable"
-- § 91
abbrev s91T := "stgb.91.1.1.punishment-for-instructions-to-a-terrorist-offence"
abbrev s91n1 := "stgb.91.1.1.1.promoting-or-making-accessible-an-instruction"
abbrev s91n2 := "stgb.91.1.1.2.obtaining-an-instruction-to-commit-an-offence"
abbrev s91A2 := "stgb.91.2.1.exclusion-of-paragraph-one-number-one"
abbrev s91A2n1 := "stgb.91.2.1.1.civic-education-art-science-research-or-reporting"
abbrev s91A2n2 := "stgb.91.2.1.2.lawful-professional-duties"
abbrev s91A3 := "stgb.91.3.1.attempt-is-punishable"
abbrev s91A4 := "stgb.91.4.1.waiver-of-punishment-for-minor-guilt"

def upTo (months : Nat) : Range := { maxMonths := months, fineMaxRates := some 360 }
def span (lo hi : Nat) : Range := { minMonths := lo, maxMonths := hi }

structure Act where
  actor : String
  intent : Evidence := .yes
  inScope : Evidence := .no
  publicForm : Evidence := .no
  opposes : Evidence := .no
  beginsDirectly : Evidence := .no
  lowGuilt : Evidence := .no
  voluntary : Evidence := .no
  seriousEffort : Evidence := .no
  authorised : Evidence := .no
  professional : Evidence := .no
  lessSevere : Evidence := .no
  civicEducation : Evidence := .no
  defendsConstitution : Evidence := .no
  artOrScience : Evidence := .no
  researchOrTeaching : Evidence := .no
  reporting : Evidence := .no
  similarPurpose : Evidence := .no
  -- § 87
  foreignOrder : Evidence := .no
  plannedSabotage : Evidence := .no
  standby : Evidence := .no
  scouts : Evidence := .no
  means : Evidence := .no
  depots : Evidence := .no
  trained : Evidence := .no
  linkAgent : Evidence := .no
  sabNorm : Evidence := .no
  sabEnterprise : Evidence := .no
  sabDisrupted : Evidence := .no
  sabThing : Evidence := .no
  sabEnergy : Evidence := .no
  givesUpConduct : Evidence := .no
  disclosesInTime : Evidence := .no
  -- § 87a
  stateMandate : Evidence := .no
  domesticOffence : Evidence := .no
  heavierPenalty : Evidence := .no
  givesMandate : Evidence := .no
  -- § 88
  leader : Evidence := .no
  single : Evidence := .no
  causes : Evidence := .no
  targetPost : Evidence := .no
  targetTelecom : Evidence := .no
  targetSupply : Evidence := .no
  targetSecurity : Evidence := .no
  outOfAction : Evidence := .no
  -- § 89
  actsOnForces : Evidence := .no
  undermines : Evidence := .no
  -- § 89a
  listedOffence : Evidence := .no
  preparesTerror : Evidence := .no
  terrorPurpose : Evidence := .no
  canHarmState : Evidence := .no
  ownIntent : Evidence := .no
  contribution : Evidence := .no
  instructs : Evidence := .no
  makesWeapons : Evidence := .no
  obtainsEssentials : Evidence := .no
  departs : Evidence := .no
  enters : Evidence := .no
  stopsPrep : Evidence := .no
  dangerAverted : Evidence := .no
  preventsCompletion : Evidence := .no
  resultWithoutHelp : Evidence := .no
  threat : Evidence := .no
  -- § 89b
  contactsAssoc : Evidence := .no
  aimsInstruct : Evidence := .no
  -- § 89c
  collects : Evidence := .no
  knowsFinance : Evidence := .no
  toSelf : Evidence := .no
  financeTarget : Evidence := .no
  -- §§ 90 bis 90c
  insultsPresident : Evidence := .no
  slander : Evidence := .no
  art188 : Evidence := .no
  insultsState : Evidence := .no
  insultsSymbols : Evidence := .no
  flagObject : Evidence := .no
  removesFlag : Evidence := .no
  insultsOrgan : Evidence := .no
  endangersStanding : Evidence := .no
  insultsEU : Evidence := .no
  euFlagObject : Evidence := .no
  removesEUFlag : Evidence := .no
  -- § 91
  guide : Evidence := .no
  promotes : Evidence := .no
  fosters : Evidence := .no
  obtains : Evidence := .no
  toCommit : Evidence := .no
  deriving Repr

private def f (label : String) (e : Evidence) (src : String) : Guard := Guard.fact label e [src]

def Act.intent3 (h : Act) (s : String) : Guard := f "Vorsatz" h.intent s
def Act.scope (h : Act) (s : String) : Guard := f "Im räumlichen Geltungsbereich dieses Gesetzes" h.inScope s
def Act.public3 (h : Act) (s : String) : Guard :=
  f "Öffentlich, in einer Versammlung oder durch Verbreiten eines Inhalts" h.publicForm s
def Act.aim (h : Act) (s : String) : Guard :=
  f "Setzt sich dadurch absichtlich für Bestrebungen gegen den Bestand oder die Sicherheit der Bundesrepublik oder gegen Verfassungsgrundsätze ein" h.opposes s
def Act.attempt (h : Act) (s : String) (g : Guard) : Guard :=
  .all [h.intent3 s, f "Setzt unmittelbar zur Tat an" h.beginsDirectly s, g]
def Act.waiver (h : Act) (s : String) (g : Guard) : Guard := .all [g, f "Schuld gering" h.lowGuilt s]
def Act.volunt (h : Act) (s : String) : Guard := f "Freiwillig" h.voluntary s
def Act.purpose (h : Act) (s : String) : Guard := .any [
  f "Staatsbürgerliche Aufklärung" h.civicEducation s,
  f "Abwehr verfassungswidriger Bestrebungen" h.defendsConstitution s,
  f "Kunst oder Wissenschaft" h.artOrScience s,
  f "Forschung oder Lehre" h.researchOrTeaching s,
  f "Berichterstattung über Vorgänge des Zeitgeschehens oder der Geschichte" h.reporting s,
  f "Ähnliche Zwecke" h.similarPurpose s]
def Act.duties (h : Act) (s : String) : Guard :=
  f "Ausschließlich Erfüllung rechtmäßiger beruflicher oder dienstlicher Pflichten" h.professional s

-- § 87
def Act.order87 (h : Act) (s : String) : Guard := .all [h.intent3 s,
  f "Auftrag einer Regierung, Vereinigung oder Einrichtung außerhalb des räumlichen Geltungsbereichs" h.foreignOrder s,
  f "Zur Vorbereitung von Sabotagehandlungen, die im Geltungsbereich begangen werden sollen" h.plannedSabotage s]
def Act.nr187 (h : Act) (s : String) : Guard :=
  f "Hält sich bereit, auf Weisung solche Handlungen zu begehen" h.standby s
def Act.nr287 (h : Act) (s : String) : Guard := f "Kundschaftet Sabotageobjekte aus" h.scouts s
def Act.nr387 (h : Act) (s : String) : Guard :=
  f "Stellt Sabotagemittel her, verschafft, verwahrt, überlässt oder führt sie ein" h.means s
def Act.nr487 (h : Act) (s : String) : Guard :=
  f "Richtet Lager oder Stützpunkte ein, unterhält oder überprüft sie" h.depots s
def Act.nr587 (h : Act) (s : String) : Guard :=
  f "Lässt sich zu Sabotagehandlungen schulen oder schult andere" h.trained s
def Act.nr687 (h : Act) (s : String) : Guard :=
  f "Stellt die Verbindung zwischen Sabotageagent und Auftraggeber her oder erhält sie aufrecht" h.linkAgent s
def Act.conduct87 (h : Act) (s : String) : Guard :=
  .any [h.nr187 s, h.nr287 s, h.nr387 s, h.nr487 s, h.nr587 s, h.nr687 s]
def Act.off87 (h : Act) (s : String) : Guard := .all [h.order87 s, h.conduct87 s, h.aim s]
def Act.sab1 (h : Act) (s : String) : Guard :=
  f "Handlung, die den Tatbestand eines der in Nr. 1 genannten Delikte verwirklicht" h.sabNorm s
def Act.sab2 (h : Act) (s : String) : Guard := .all [
  f "Betrieb eines für Landesverteidigung, Zivilschutz oder Gesamtwirtschaft wichtigen Unternehmens" h.sabEnterprise s,
  f "Betrieb wird verhindert oder gestört" h.sabDisrupted s,
  .any [f "Betriebssache zerstört, beschädigt, beseitigt, verändert oder unbrauchbar gemacht" h.sabThing s,
    f "Betriebsenergie entzogen" h.sabEnergy s]]
def Act.sabotage87 (h : Act) (s : String) : Guard := .any [h.sab1 s, h.sab2 s]
def Act.relief87 (h : Act) (s : String) : Guard := .all [h.off87 s, h.volunt s,
  f "Gibt sein Verhalten auf" h.givesUpConduct s,
  f "Offenbart sein Wissen so rechtzeitig einer Dienststelle, dass die Sabotagehandlungen noch verhindert werden können" h.disclosesInTime s]

-- § 87a
def Act.base87a (h : Act) (s : String) : Guard := .all [h.intent3 s,
  f "Auftrag einer staatlichen Stelle einer fremden Macht" h.stateMandate s,
  f "Begeht in der Bundesrepublik Deutschland eine vorsätzliche rechtswidrige Tat" h.domesticOffence s]
def Act.heavier87a (h : Act) (s : String) : Guard :=
  .neg (f "Tat ist in anderen Vorschriften mit schwererer Strafe bedroht" h.heavierPenalty s)
def Act.off87a1 (h : Act) (s : String) : Guard := .all [h.base87a s, h.heavier87a s]
def Act.off87a2 (h : Act) (s : String) : Guard := .all [h.intent3 s,
  f "Erteilt einen solchen Auftrag" h.givesMandate s, h.heavier87a s]

-- § 88
def Act.actor88 (h : Act) (s : String) : Guard := .all [h.intent3 s,
  .any [f "Rädelsführer oder Hintermann einer Gruppe" h.leader s, f "Als einzelner, ohne mit oder für eine Gruppe zu handeln" h.single s],
  f "Bewirkt absichtlich" h.causes s, h.scope s]
def Act.nr188 (h : Act) (s : String) : Guard :=
  f "Unternehmen oder Anlagen der öffentlichen Versorgung mit Postdienstleistungen oder des öffentlichen Verkehrs" h.targetPost s
def Act.nr288 (h : Act) (s : String) : Guard :=
  f "Telekommunikationsanlagen, die öffentlichen Zwecken dienen" h.targetTelecom s
def Act.nr388 (h : Act) (s : String) : Guard :=
  f "Unternehmen oder Anlagen der öffentlichen Versorgung oder sonst lebenswichtig" h.targetSupply s
def Act.nr488 (h : Act) (s : String) : Guard :=
  f "Dienststellen, Anlagen, Einrichtungen oder Gegenstände der öffentlichen Sicherheit oder Ordnung" h.targetSecurity s
def Act.target88 (h : Act) (s : String) : Guard := .any [h.nr188 s, h.nr288 s, h.nr388 s, h.nr488 s]
def Act.out88 (h : Act) (s : String) : Guard :=
  f "Ganz oder zum Teil außer Tätigkeit gesetzt oder den bestimmungsmäßigen Zwecken entzogen" h.outOfAction s
def Act.core88 (h : Act) (s : String) : Guard := .all [h.actor88 s, h.target88 s, h.out88 s, h.aim s]
def Act.attempt88 (h : Act) (s : String) : Guard := .all [h.attempt s (.all [.any [
  f "Rädelsführer oder Hintermann einer Gruppe" h.leader s, f "Als einzelner, ohne mit oder für eine Gruppe zu handeln" h.single s],
  h.scope s, h.target88 s]), h.aim s]

-- § 89
def Act.force89 (h : Act) (s : String) : Guard :=
  f "Wirkt planmäßig auf Angehörige der Bundeswehr oder eines öffentlichen Sicherheitsorgans ein" h.actsOnForces s
def Act.under89 (h : Act) (s : String) : Guard :=
  f "Um deren pflichtmäßige Bereitschaft zum Schutz der Sicherheit oder der verfassungsmäßigen Ordnung zu untergraben" h.undermines s
def Act.core89 (h : Act) (s : String) : Guard := .all [h.intent3 s, h.force89 s, h.under89 s, h.aim s]
def Act.attempt89 (h : Act) (s : String) : Guard := .all [h.attempt s (h.force89 s), h.aim s]

-- § 89a
def Act.offence89a (h : Act) (s : String) : Guard := .all [
  f "Terroristische Straftat nach Absatz 1 Satz 2 Nummer 1 bis 8" h.listedOffence s,
  f "Bereitet vor" h.preparesTerror s]
def Act.aimed89a (h : Act) (s : String) : Guard := .all [
  f "Tat bestimmt, die Bevölkerung einzuschüchtern, eine Behörde zu nötigen oder Grundstrukturen zu beseitigen" h.terrorPurpose s,
  f "Kann einen Staat oder eine internationale Organisation erheblich schädigen" h.canHarmState s]
def Act.nr189a (h : Act) (s : String) : Guard :=
  f "Unterweist oder lässt sich unterweisen in Waffen, Sprengstoffen oder sonstigen Fertigkeiten" h.instructs s
def Act.nr289a (h : Act) (s : String) : Guard :=
  f "Stellt Stoffe, Vorrichtungen, Waffen oder gefährliche Werkzeuge her oder verschafft sie sich" h.makesWeapons s
def Act.nr389a (h : Act) (s : String) : Guard :=
  f "Verschafft sich oder verwahrt wesentliche Gegenstände oder Stoffe" h.obtainsEssentials s
def Act.nr489a (h : Act) (s : String) : Guard :=
  f "Reist aus der Bundesrepublik aus, um eine terroristische Straftat zu begehen oder sich an einer Vereinigung zu beteiligen" h.departs s
def Act.nr589a (h : Act) (s : String) : Guard :=
  f "Reist in die Bundesrepublik ein, um eine terroristische Straftat zu begehen oder sich an einer Vereinigung zu beteiligen" h.enters s
def Act.intent89a (h : Act) (s : String) : Guard := .any [
  f "In der Absicht, die Straftat selbst zu begehen" h.ownIntent s,
  f "Im Wissen oder in der Absicht, einen wirksamen Beitrag zur Tat eines anderen zu leisten" h.contribution s]
def Act.acts89a (h : Act) (s : String) : Guard := .any [
  .all [.any [h.nr189a s, h.nr289a s, h.nr389a s], h.intent89a s], h.nr489a s, h.nr589a s]
def Act.core89a (h : Act) (s : String) : Guard :=
  .all [h.intent3 s, h.offence89a s, h.aimed89a s, h.acts89a s]
def Act.relief89a (h : Act) (s : String) : Guard := .all [h.core89a s, h.volunt s,
  .any [.all [f "Gibt die weitere Vorbereitung auf" h.stopsPrep s,
    f "Wendet die von ihm verursachte und erkannte Gefahr ab oder mindert sie wesentlich" h.dangerAverted s],
    f "Verhindert die Vollendung der Tat" h.preventsCompletion s]]
def Act.effort89a (h : Act) (s : String) : Guard := .all [h.core89a s, h.volunt s,
  f "Gefahr abgewendet oder Vollendung verhindert ohne Zutun des Täters" h.resultWithoutHelp s,
  f "Ernsthaftes Bemühen" h.seriousEffort s]
def Act.threat89a (h : Act) (s : String) : Guard := .all [h.intent3 s,
  f "Droht an, eine terroristische Straftat zu begehen" h.threat s]

-- § 89b
def Act.base89b (h : Act) (s : String) : Guard := .all [h.intent3 s,
  f "In der Absicht, sich in der Begehung einer terroristischen Straftat unterweisen zu lassen" h.aimsInstruct s,
  f "Nimmt zu einer Vereinigung im Sinne des § 129a Beziehungen auf oder unterhält sie" h.contactsAssoc s]
def Act.off89b (h : Act) (s : String) : Guard := .all [h.base89b s, .neg (h.duties s)]
def Act.excluded89b (h : Act) (s : String) : Guard := .all [h.base89b s, h.duties s]

-- § 89c
def Act.assets89c (h : Act) (s : String) : Guard := .all [h.intent3 s,
  f "Sammelt, nimmt entgegen oder stellt Vermögenswerte zur Verfügung" h.collects s,
  f "Terroristische Straftat nach § 89a Abs. 1 Satz 2 Nr. 1 bis 8 oder Straftat nach § 89a Abs. 2 Nr. 2, 4 oder 5" h.financeTarget s]
def Act.core89c1 (h : Act) (s : String) : Guard := .all [h.assets89c s,
  f "Mit dem Wissen oder in der Absicht, dass eine andere Person die Vermögenswerte zur Tat verwendet" h.knowsFinance s]
def Act.core89c2 (h : Act) (s : String) : Guard := .all [h.assets89c s,
  f "Um selbst die Tat zu begehen" h.toSelf s]

-- § 90
def Act.base90 (h : Act) (s : String) : Guard := .all [h.intent3 s, h.public3 s,
  f "Verunglimpft den Bundespräsidenten" h.insultsPresident s]
def Act.slander90 (h : Act) (s : String) : Guard :=
  f "Die Tat ist eine Verleumdung (§ 187)" h.slander s
def Act.qualified90 (h : Act) (s : String) : Guard := .all [h.base90 s, .any [h.slander90 s, h.aim s]]
def Act.mitigation90 (h : Act) (s : String) : Guard := .all [h.base90 s,
  f "Minder schwerer Fall" h.lessSevere s, .neg (f "Voraussetzungen des § 188 erfüllt" h.art188 s)]

-- § 90a
def Act.nr190a (h : Act) (s : String) : Guard :=
  f "Beschimpft oder verächtlich macht die Bundesrepublik, ein Land oder die verfassungsmäßige Ordnung" h.insultsState s
def Act.nr290a (h : Act) (s : String) : Guard :=
  f "Verunglimpft Farben, Flagge, Wappen oder Hymne der Bundesrepublik oder eines Landes" h.insultsSymbols s
def Act.off90a1 (h : Act) (s : String) : Guard :=
  .all [h.intent3 s, h.public3 s, .any [h.nr190a s, h.nr290a s]]
def Act.flag90a (h : Act) (s : String) : Guard := .all [h.intent3 s,
  f "Öffentlich gezeigte Flagge oder öffentlich angebrachtes Hoheitszeichen der Bundesrepublik oder eines Landes" h.flagObject s,
  f "Entfernt, zerstört, beschädigt, macht unbrauchbar oder unkenntlich oder verübt beschimpfenden Unfug" h.removesFlag s]
def Act.attempt90a (h : Act) (s : String) : Guard :=
  h.attempt s (f "Öffentlich gezeigte Flagge oder Hoheitszeichen als Tatobjekt" h.flagObject s)
def Act.core90a (h : Act) (s : String) : Guard := .any [h.off90a1 s, h.flag90a s]

-- § 90b
def Act.core90b (h : Act) (s : String) : Guard := .all [h.intent3 s, h.public3 s,
  f "Verunglimpft ein Verfassungsorgan oder eines seiner Mitglieder in dieser Eigenschaft" h.insultsOrgan s,
  f "In einer das Ansehen des Staates gefährdenden Weise" h.endangersStanding s, h.aim s]

-- § 90c
def Act.sym90c (h : Act) (s : String) : Guard := .all [h.intent3 s, h.public3 s,
  f "Verunglimpft die Flagge oder die Hymne der Europäischen Union" h.insultsEU s]
def Act.flag90c (h : Act) (s : String) : Guard := .all [h.intent3 s,
  f "Öffentlich gezeigte Flagge der Europäischen Union" h.euFlagObject s,
  f "Entfernt, zerstört, beschädigt, macht unbrauchbar oder unkenntlich oder verübt beschimpfenden Unfug" h.removesEUFlag s]
def Act.attempt90c (h : Act) (s : String) : Guard :=
  h.attempt s (f "Öffentlich gezeigte Flagge der Europäischen Union als Tatobjekt" h.euFlagObject s)

-- § 91
def Act.tat91n1 (h : Act) (s : String) : Guard := .all [h.intent3 s,
  f "Inhalt, der geeignet ist, als Anleitung zu einer terroristischen Straftat zu dienen" h.guide s,
  f "Preist an oder macht einer anderen Person zugänglich" h.promotes s,
  f "Umstände der Verbreitung sind geeignet, die Bereitschaft zu einer solchen Straftat zu fördern oder zu wecken" h.fosters s]
def Act.tat91n2 (h : Act) (s : String) : Guard := .all [h.intent3 s,
  f "Inhalt, der geeignet ist, als Anleitung zu einer terroristischen Straftat zu dienen" h.guide s,
  f "Verschafft sich den Inhalt" h.obtains s,
  f "Um eine terroristische Straftat zu begehen" h.toCommit s]
def Act.excluded91 (h : Act) (s : String) : Guard := .all [h.tat91n1 s, .any [h.purpose s, h.duties s]]
def Act.off91n1 (h : Act) (s : String) : Guard := .all [h.tat91n1 s, .neg (.any [h.purpose s, h.duties s])]
def Act.off91 (h : Act) (s : String) : Guard := .any [h.off91n1 s, h.tat91n2 s]

def Act.findings (h : Act) : List (Branch String) :=
  let b := fun (id src : String) (out : String) (g : Guard) => (⟨id, [src], h.actor, out, g, none⟩ : Branch String)
  let t := fun (name : String) (r : Range) => s!"{name}: {r.text}"
  let relief := fun (r : Range) => s!"Milderung nach § 49 Abs. 2 ({(Mitigation.discretionary r).text}) oder Absehen von Strafe möglich"
  [b "stgb-87-1-h" s87H "Auftrag einer ausländischen Stelle zur Vorbereitung von Sabotage befolgt" (h.order87 s87H),
   b "stgb-87-1-1" s87n1 "Bereithalten zur Sabotage auf Weisung" (h.nr187 s87n1),
   b "stgb-87-1-2" s87n2 "Auskundschaften von Sabotageobjekten" (h.nr287 s87n2),
   b "stgb-87-1-3" s87n3 "Umgang mit Sabotagemitteln" (h.nr387 s87n3),
   b "stgb-87-1-4" s87n4 "Lager oder Stützpunkte für Sabotagemittel" (h.nr487 s87n4),
   b "stgb-87-1-5" s87n5 "Schulung zu Sabotagehandlungen" (h.nr587 s87n5),
   b "stgb-87-1-6" s87n6 "Verbindung zwischen Sabotageagent und Auftraggeber" (h.nr687 s87n6),
   b "stgb-87-1-e" s87E "Einsatz für Bestrebungen gegen Bestand oder Sicherheit" (h.aim s87E),
   b "stgb-87-1-t" s87T (t "Agententätigkeit zu Sabotagezwecken" (upTo 60)) (h.off87 s87T),
   b "stgb-87-2-h" s87A2H "Sabotagehandlung im Sinne des Absatzes 1" (h.sabotage87 s87A2H),
   b "stgb-87-2-1" s87A2n1 "Handlung, die einen der genannten Straftatbestände verwirklicht" (h.sab1 s87A2n1),
   b "stgb-87-2-2" s87A2n2 "Störung eines wichtigen Unternehmens durch Eingriff in Betriebssache oder Energie" (h.sab2 s87A2n2),
   b "stgb-87-3" s87A3 "Absehen von Strafe bei Aufgabe und rechtzeitiger Offenbarung möglich" (h.relief87 s87A3),
   b "stgb-87a-1-h" s87aH "Auftrag einer fremden Macht durch Inlandstat befolgt" (h.base87a s87aH),
   b "stgb-87a-1-s" s87aS "Keine schwerere Strafdrohung in anderen Vorschriften" (h.heavier87a s87aS),
   b "stgb-87a-1-t" s87aT (t "Ausübung fremder Einflussnahme" (upTo 60)) (h.off87a1 s87aT),
   b "stgb-87a-2" s87aA2 (t "Erteilen eines solchen Auftrags" (upTo 60)) (h.off87a2 s87aA2),
   b "stgb-88-1-h" s88H "Störhandlungen als Rädelsführer, Hintermann oder einzelner absichtlich bewirkt" (h.actor88 s88H),
   b "stgb-88-1-1" s88n1 "Post oder öffentlicher Verkehr" (h.nr188 s88n1),
   b "stgb-88-1-2" s88n2 "Öffentliche Telekommunikationsanlagen" (h.nr288 s88n2),
   b "stgb-88-1-3" s88n3 "Öffentliche Versorgung oder lebenswichtige Unternehmen" (h.nr388 s88n3),
   b "stgb-88-1-4" s88n4 "Einrichtungen der öffentlichen Sicherheit oder Ordnung" (h.nr488 s88n4),
   b "stgb-88-1-o" s88O "Außer Tätigkeit gesetzt oder den Zwecken entzogen" (h.out88 s88O),
   b "stgb-88-1-e" s88E "Einsatz für Bestrebungen gegen Bestand oder Sicherheit" (h.aim s88E),
   b "stgb-88-1-t" s88T (t "Verfassungsfeindliche Sabotage" (upTo 60)) (h.core88 s88T),
   b "stgb-88-2" s88A2 "Versuch ist strafbar" (h.attempt88 s88A2),
   b "stgb-89-1-h" s89H "Planmäßiges Einwirken auf Bundeswehr oder Sicherheitsorgane" (h.force89 s89H),
   b "stgb-89-1-u" s89U "Untergraben der pflichtmäßigen Bereitschaft zum Schutz der Sicherheit" (h.under89 s89U),
   b "stgb-89-1-e" s89E "Einsatz für Bestrebungen gegen Bestand oder Sicherheit" (h.aim s89E),
   b "stgb-89-1-t" s89T (t "Verfassungsfeindliche Einwirkung" (upTo 60)) (h.core89 s89T),
   b "stgb-89-2" s89A2 "Versuch ist strafbar" (h.attempt89 s89A2),
   b "stgb-89-3" s89A3 "Absehen von Strafe bei geringer Schuld möglich" (h.waiver s89A3 (h.core89 s89A3)),
   b "stgb-89a-1-h" s89aH "Vorbereitung einer terroristischen Straftat" (h.offence89a s89aH),
   b "stgb-89a-1-i" s89aI "Absicht, die Tat selbst zu begehen, oder Wissen um einen wirksamen Beitrag" (h.intent89a s89aI),
   b "stgb-89a-1-t" s89aT (t "Vorbereitung einer terroristischen Straftat" (span 6 120)) (h.core89a s89aT),
   b "stgb-89a-1-s2" s89aS2 "Bestimmung zur Einschüchterung oder Nötigung und Eignung zur erheblichen Schädigung" (h.aimed89a s89aS2),
   b "stgb-89a-2" s89aA2 "Nur bei einer der genannten Vorbereitungshandlungen" (h.acts89a s89aA2),
   b "stgb-89a-2-1" s89aN1 "Unterweisen oder Sich-unterweisen-Lassen" (h.nr189a s89aN1),
   b "stgb-89a-2-2" s89aN2 "Herstellen oder Verschaffen von Waffen, Stoffen oder Vorrichtungen" (h.nr289a s89aN2),
   b "stgb-89a-2-3" s89aN3 "Verschaffen oder Verwahren wesentlicher Gegenstände" (h.nr389a s89aN3),
   b "stgb-89a-2-4" s89aN4 "Ausreise zu terroristischem Zweck" (h.nr489a s89aN4),
   b "stgb-89a-2-5" s89aN5 "Einreise zu terroristischem Zweck" (h.nr589a s89aN5),
   b "stgb-89a-5" s89aA5 (t "Minder schwerer Fall der Vorbereitung" (span 3 60)) (.all [h.core89a s89aA5, f "Minder schwerer Fall" h.lessSevere s89aA5]),
   b "stgb-89a-7-a" s89aA7a (relief (span 6 120)) (h.relief89a s89aA7a),
   b "stgb-89a-7-b" s89aA7b (relief (span 6 120)) (h.effort89a s89aA7b),
   b "stgb-89a-8" s89aA8 (t "Androhen einer terroristischen Straftat" (span 3 60)) (h.threat89a s89aA8),
   b "stgb-89b-1-h" s89bH "Beziehungen zu einer terroristischen Vereinigung in Unterweisungsabsicht" (h.base89b s89bH),
   b "stgb-89b-1-t" s89bT (t "Aufnahme von Beziehungen zur Begehung einer terroristischen Straftat" (upTo 36)) (h.off89b s89bT),
   b "stgb-89b-2" s89bA2 "Ausschluss bei ausschließlich rechtmäßigen beruflichen oder dienstlichen Pflichten" (h.excluded89b s89bA2),
   b "stgb-89b-5" s89bA5 "Absehen von Strafe bei geringer Schuld möglich" (h.waiver s89bA5 (h.off89b s89bA5)),
   b "stgb-89c-1-h" s89cH "Vermögenswerte mit Wissen um die Verwendung zu einer terroristischen Straftat" (h.core89c1 s89cH),
   b "stgb-89c-1-t" s89cT (t "Terrorismusfinanzierung" (span 6 120)) (h.core89c1 s89cT),
   b "stgb-89c-1-s2" s89cS2 (t "Vermögenswerte, um selbst eine terroristische Straftat zu begehen" (span 6 120)) (h.core89c2 s89cS2),
   b "stgb-90-1-h" s90H "Öffentliche Verunglimpfung des Bundespräsidenten" (h.base90 s90H),
   b "stgb-90-1-t" s90T (t "Verunglimpfung des Bundespräsidenten" (span 3 60)) (h.base90 s90T),
   b "stgb-90-2" s90A2 (relief (span 3 60)) (h.mitigation90 s90A2),
   b "stgb-90-3-t" s90A3T (t "Qualifizierte Verunglimpfung des Bundespräsidenten" (span 6 60)) (h.qualified90 s90A3T),
   b "stgb-90-3-v" s90A3V "Die Tat ist eine Verleumdung" (.all [h.base90 s90A3V, h.slander90 s90A3V]),
   b "stgb-90-3-e" s90A3E "Einsatz für Bestrebungen gegen den Bestand der Bundesrepublik" (.all [h.base90 s90A3E, h.aim s90A3E]),
   b "stgb-90-4" s90A4 "Verfolgung nur mit Ermächtigung des Bundespräsidenten" (.all [h.base90 s90A4, f "Ermächtigung des Bundespräsidenten liegt vor" h.authorised s90A4]),
   b "stgb-90a-1-h" s90aH "Öffentlich, in einer Versammlung oder durch Verbreiten eines Inhalts" (.all [h.intent3 s90aH, h.public3 s90aH]),
   b "stgb-90a-1-1" s90an1 "Beschimpfen oder böswilliges Verächtlichmachen des Staates" (h.nr190a s90an1),
   b "stgb-90a-1-2" s90an2 "Verunglimpfen der Farben, Flagge, Wappen oder Hymne" (h.nr290a s90an2),
   b "stgb-90a-1-t" s90aT (t "Verunglimpfung des Staates und seiner Symbole" (upTo 36)) (h.off90a1 s90aT),
   b "stgb-90a-2" s90aA2 (t "Entfernen oder Beschädigen einer Flagge oder eines Hoheitszeichens" (upTo 36)) (h.flag90a s90aA2),
   b "stgb-90a-2-s2" s90aA2S2 "Versuch ist strafbar" (h.attempt90a s90aA2S2),
   b "stgb-90a-3" s90aA3 (t "Verunglimpfung des Staates mit verfassungsfeindlichem Einsatz" (upTo 60))
     (.all [h.core90a s90aA3, h.aim s90aA3]),
   b "stgb-90b-1-h" s90bH "Öffentliche Verunglimpfung eines Verfassungsorgans in das Ansehen gefährdender Weise" (.all [h.intent3 s90bH, h.public3 s90bH,
     f "Verunglimpft ein Verfassungsorgan oder eines seiner Mitglieder in dieser Eigenschaft" h.insultsOrgan s90bH,
     f "In einer das Ansehen des Staates gefährdenden Weise" h.endangersStanding s90bH]),
   b "stgb-90b-1-e" s90bE "Einsatz für Bestrebungen gegen den Bestand der Bundesrepublik" (h.aim s90bE),
   b "stgb-90b-1-t" s90bT (t "Verfassungsfeindliche Verunglimpfung von Verfassungsorganen" (span 3 60)) (h.core90b s90bT),
   b "stgb-90b-2" s90bA2 "Verfolgung nur mit Ermächtigung des Verfassungsorgans oder Mitglieds" (.all [h.core90b s90bA2,
     f "Ermächtigung des betroffenen Verfassungsorgans oder Mitglieds liegt vor" h.authorised s90bA2]),
   b "stgb-90c-1-h" s90cH "Verunglimpfung der Flagge oder Hymne der Europäischen Union" (h.sym90c s90cH),
   b "stgb-90c-1-t" s90cT (t "Verunglimpfung von Symbolen der Europäischen Union" (upTo 36)) (h.sym90c s90cT),
   b "stgb-90c-2" s90cA2 (t "Entfernen oder Beschädigen einer Unionsflagge" (upTo 36)) (h.flag90c s90cA2),
   b "stgb-90c-2-s2" s90cA2S2 "Versuch ist strafbar" (h.attempt90c s90cA2S2),
   b "stgb-91-1-t" s91T (t "Anleitung zur Begehung einer terroristischen Straftat" (upTo 36)) (h.off91 s91T),
   b "stgb-91-1-1" s91n1 "Anpreisen oder Zugänglichmachen einer Anleitung" (h.tat91n1 s91n1),
   b "stgb-91-1-2" s91n2 "Sich-Verschaffen einer Anleitung, um eine Tat zu begehen" (h.tat91n2 s91n2),
   b "stgb-91-2" s91A2 "Nummer 1 ist bei privilegiertem Zweck oder beruflicher Pflicht nicht anzuwenden" (h.excluded91 s91A2),
   b "stgb-91-2-1" s91A2n1 "Staatsbürgerliche Aufklärung, Kunst, Wissenschaft, Forschung oder Berichterstattung" (h.purpose s91A2n1),
   b "stgb-91-2-2" s91A2n2 "Ausschließlich rechtmäßige berufliche oder dienstliche Pflichten" (h.duties s91A2n2),
   b "stgb-91-3" s91A3 "Versuch der Nummer 1 ist strafbar" (h.attempt s91A3 (f "Inhalt, der als Anleitung zu einer terroristischen Straftat dienen kann" h.guide s91A3)),
   b "stgb-91-4" s91A4 "Absehen von Strafe bei geringer Schuld möglich" (h.waiver s91A4 (h.off91 s91A4))]


namespace Examples

def base : Act := { actor := "Anna Meier" }
def agent : Act := { base with foreignOrder := .yes, plannedSabotage := .yes, standby := .yes, opposes := .yes }
def agentSabotage : Act := { agent with sabNorm := .yes }
def agentRegret : Act := { agent with voluntary := .yes, givesUpConduct := .yes, disclosesInTime := .yes }
def influence : Act := { base with stateMandate := .yes, domesticOffence := .yes }
def sponsor : Act := { base with givesMandate := .yes }
def sabotage : Act := { base with inScope := .yes, leader := .yes, causes := .yes, targetPost := .yes, outOfAction := .yes, opposes := .yes }
def lone : Act := { sabotage with leader := .no, single := .yes }
def subversion : Act := { base with actsOnForces := .yes, undermines := .yes, opposes := .yes }
def terror : Act := { base with listedOffence := .yes, preparesTerror := .yes, terrorPurpose := .yes, canHarmState := .yes, ownIntent := .yes, instructs := .yes }
def terrorRegret : Act := { terror with voluntary := .yes, stopsPrep := .yes, dangerAverted := .yes }
def terrorEffort : Act := { terror with voluntary := .yes, resultWithoutHelp := .yes, seriousEffort := .yes }
def contact : Act := { base with aimsInstruct := .yes, contactsAssoc := .yes }
def finance : Act := { base with collects := .yes, financeTarget := .yes, knowsFinance := .yes }
def insultP : Act := { base with publicForm := .yes, insultsPresident := .yes }
def insultS : Act := { base with publicForm := .yes, insultsState := .yes }
def banner : Act := { base with flagObject := .yes, removesFlag := .yes }
def organ : Act := { base with publicForm := .yes, insultsOrgan := .yes, endangersStanding := .yes, opposes := .yes }
def union : Act := { base with publicForm := .yes, insultsEU := .yes }
def euBanner : Act := { base with euFlagObject := .yes, removesEUFlag := .yes }
def manual : Act := { base with guide := .yes, promotes := .yes, fosters := .yes }
def download : Act := { base with guide := .yes, obtains := .yes, toCommit := .yes }

theorem sabotage_agency_and_foreign_influence_need_order_conduct_and_aim :
    (agent.off87 s87T).established ∧
    (({ agent with standby := .no, scouts := .yes } : Act).off87 s87T).established ∧
    (({ agent with standby := .no, means := .yes } : Act).off87 s87T).established ∧
    (({ agent with standby := .no, depots := .yes } : Act).off87 s87T).established ∧
    (({ agent with standby := .no, trained := .yes } : Act).off87 s87T).established ∧
    (({ agent with standby := .no, linkAgent := .yes } : Act).off87 s87T).established ∧
    (({ agent with foreignOrder := .no } : Act).off87 s87T).established false ∧
    (({ agent with plannedSabotage := .no } : Act).off87 s87T).established false ∧
    (({ agent with standby := .no } : Act).off87 s87T).established false ∧
    (({ agent with opposes := .no } : Act).off87 s87T).established false ∧
    (({ agent with intent := .no } : Act).off87 s87T).established false ∧
    (agentSabotage.sabotage87 s87A2H).established ∧
    (({ base with sabEnterprise := .yes, sabDisrupted := .yes, sabEnergy := .yes } : Act).sab2 s87A2n2).established ∧
    (({ base with sabEnterprise := .yes, sabEnergy := .yes } : Act).sab2 s87A2n2).established false ∧
    (base.sabotage87 s87A2H).established false ∧
    (agentRegret.relief87 s87A3).established ∧
    (({ agentRegret with disclosesInTime := .no } : Act).relief87 s87A3).established false ∧
    (({ agentRegret with voluntary := .no } : Act).relief87 s87A3).established false ∧
    (influence.off87a1 s87aT).established ∧
    (({ influence with heavierPenalty := .yes } : Act).off87a1 s87aT).established false ∧
    (({ influence with stateMandate := .no } : Act).off87a1 s87aT).established false ∧
    (({ influence with domesticOffence := .no } : Act).off87a1 s87aT).established false ∧
    (sponsor.off87a2 s87aA2).established ∧
    (({ sponsor with heavierPenalty := .yes } : Act).off87a2 s87aA2).established false ∧
    (base.off87a2 s87aA2).established false := by
  decide +kernel

theorem constitutional_sabotage_and_influence_need_actor_target_effect_and_aim :
    (sabotage.core88 s88T).established ∧
    (lone.core88 s88T).established ∧
    (({ sabotage with targetPost := .no, targetTelecom := .yes } : Act).core88 s88T).established ∧
    (({ sabotage with targetPost := .no, targetSupply := .yes } : Act).core88 s88T).established ∧
    (({ sabotage with targetPost := .no, targetSecurity := .yes } : Act).core88 s88T).established ∧
    (({ sabotage with leader := .no } : Act).core88 s88T).established false ∧
    (({ sabotage with causes := .no } : Act).core88 s88T).established false ∧
    (({ sabotage with inScope := .no } : Act).core88 s88T).established false ∧
    (({ sabotage with targetPost := .no } : Act).core88 s88T).established false ∧
    (({ sabotage with outOfAction := .no } : Act).core88 s88T).established false ∧
    (({ sabotage with opposes := .no } : Act).core88 s88T).established false ∧
    (({ sabotage with outOfAction := .no, beginsDirectly := .yes } : Act).attempt88 s88A2).established ∧
    (sabotage.attempt88 s88A2).established false ∧
    (subversion.core89 s89T).established ∧
    (({ subversion with actsOnForces := .no } : Act).core89 s89T).established false ∧
    (({ subversion with undermines := .no } : Act).core89 s89T).established false ∧
    (({ subversion with opposes := .no } : Act).core89 s89T).established false ∧
    (({ subversion with intent := .no } : Act).core89 s89T).established false ∧
    (({ subversion with actsOnForces := .no, undermines := .no, beginsDirectly := .yes } : Act).attempt89 s89A2).established false ∧
    (({ subversion with beginsDirectly := .yes } : Act).attempt89 s89A2).established ∧
    (({ subversion with lowGuilt := .yes } : Act).waiver s89A3 (subversion.core89 s89A3)).established ∧
    (subversion.waiver s89A3 (subversion.core89 s89A3)).established false := by
  decide +kernel

theorem terror_preparation_contact_and_financing_need_offence_purpose_act_and_intent :
    (terror.core89a s89aT).established ∧
    (({ terror with instructs := .no, makesWeapons := .yes } : Act).core89a s89aT).established ∧
    (({ terror with instructs := .no, obtainsEssentials := .yes } : Act).core89a s89aT).established ∧
    (({ terror with ownIntent := .no, instructs := .no, departs := .yes } : Act).core89a s89aT).established ∧
    (({ terror with ownIntent := .no, instructs := .no, enters := .yes } : Act).core89a s89aT).established ∧
    (({ terror with ownIntent := .no, contribution := .yes } : Act).core89a s89aT).established ∧
    (({ terror with ownIntent := .no } : Act).core89a s89aT).established false ∧
    (({ terror with listedOffence := .no } : Act).core89a s89aT).established false ∧
    (({ terror with terrorPurpose := .no } : Act).core89a s89aT).established false ∧
    (({ terror with canHarmState := .no } : Act).core89a s89aT).established false ∧
    (({ terror with instructs := .no } : Act).core89a s89aT).established false ∧
    (terrorRegret.relief89a s89aA7a).established ∧
    (({ terrorRegret with voluntary := .no } : Act).relief89a s89aA7a).established false ∧
    (({ terrorRegret with dangerAverted := .no } : Act).relief89a s89aA7a).established false ∧
    (({ terrorRegret with stopsPrep := .no, dangerAverted := .no, preventsCompletion := .yes } : Act).relief89a s89aA7a).established ∧
    (terrorEffort.effort89a s89aA7b).established ∧
    (({ terrorEffort with seriousEffort := .no } : Act).effort89a s89aA7b).established false ∧
    (({ base with threat := .yes } : Act).threat89a s89aA8).established ∧
    (base.threat89a s89aA8).established false ∧
    (contact.off89b s89bT).established ∧
    (({ contact with professional := .yes } : Act).off89b s89bT).established false ∧
    (({ contact with professional := .yes } : Act).excluded89b s89bA2).established ∧
    (({ contact with aimsInstruct := .no } : Act).off89b s89bT).established false ∧
    (({ contact with contactsAssoc := .no } : Act).off89b s89bT).established false ∧
    (({ contact with lowGuilt := .yes } : Act).waiver s89bA5 (contact.off89b s89bA5)).established ∧
    (finance.core89c1 s89cT).established ∧
    (({ finance with knowsFinance := .no } : Act).core89c1 s89cT).established false ∧
    (({ finance with financeTarget := .no } : Act).core89c1 s89cT).established false ∧
    (({ finance with collects := .no } : Act).core89c1 s89cT).established false ∧
    (({ finance with knowsFinance := .no, toSelf := .yes } : Act).core89c2 s89cS2).established ∧
    (({ finance with knowsFinance := .no } : Act).core89c2 s89cS2).established false := by
  decide +kernel

theorem defamation_offences_need_public_form_object_and_aim_with_authorisation :
    (insultP.base90 s90T).established ∧
    (({ insultP with publicForm := .no } : Act).base90 s90T).established false ∧
    (({ insultP with insultsPresident := .no } : Act).base90 s90T).established false ∧
    (({ insultP with intent := .no } : Act).base90 s90T).established false ∧
    (({ insultP with slander := .yes } : Act).qualified90 s90A3T).established ∧
    (({ insultP with opposes := .yes } : Act).qualified90 s90A3T).established ∧
    (insultP.qualified90 s90A3T).established false ∧
    (({ insultP with lessSevere := .yes } : Act).mitigation90 s90A2).established ∧
    (({ insultP with lessSevere := .yes, art188 := .yes } : Act).mitigation90 s90A2).established false ∧
    (insultP.mitigation90 s90A2).established false ∧
    (insultS.off90a1 s90aT).established ∧
    (({ insultS with insultsState := .no, insultsSymbols := .yes } : Act).off90a1 s90aT).established ∧
    (({ insultS with publicForm := .no } : Act).off90a1 s90aT).established false ∧
    (({ insultS with insultsState := .no } : Act).off90a1 s90aT).established false ∧
    (banner.flag90a s90aA2).established ∧
    (({ banner with flagObject := .no } : Act).flag90a s90aA2).established false ∧
    (({ banner with removesFlag := .no, beginsDirectly := .yes, flagObject := .yes } : Act).attempt90a s90aA2S2).established ∧
    (banner.attempt90a s90aA2S2).established false ∧
    (organ.core90b s90bT).established ∧
    (({ organ with endangersStanding := .no } : Act).core90b s90bT).established false ∧
    (({ organ with opposes := .no } : Act).core90b s90bT).established false ∧
    (({ organ with insultsOrgan := .no } : Act).core90b s90bT).established false ∧
    (union.sym90c s90cT).established ∧
    (({ union with publicForm := .no } : Act).sym90c s90cT).established false ∧
    (({ union with insultsEU := .no } : Act).sym90c s90cT).established false ∧
    (euBanner.flag90c s90cA2).established ∧
    (({ euBanner with euFlagObject := .no } : Act).flag90c s90cA2).established false ∧
    (({ euBanner with removesEUFlag := .no, beginsDirectly := .yes } : Act).attempt90c s90cA2S2).established ∧
    (euBanner.attempt90c s90cA2S2).established false := by
  decide +kernel

theorem terror_instructions_need_content_distribution_and_no_exclusion :
    (manual.off91n1 s91n1).established ∧
    (({ manual with guide := .no } : Act).off91n1 s91n1).established false ∧
    (({ manual with promotes := .no } : Act).off91n1 s91n1).established false ∧
    (({ manual with fosters := .no } : Act).off91n1 s91n1).established false ∧
    (({ manual with artOrScience := .yes } : Act).off91n1 s91n1).established false ∧
    (({ manual with artOrScience := .yes } : Act).excluded91 s91A2).established ∧
    (({ manual with professional := .yes } : Act).excluded91 s91A2).established ∧
    (({ manual with reporting := .yes } : Act).off91n1 s91n1).established false ∧
    (manual.excluded91 s91A2).established false ∧
    (download.tat91n2 s91n2).established ∧
    (({ download with obtains := .no } : Act).tat91n2 s91n2).established false ∧
    (({ download with toCommit := .no } : Act).tat91n2 s91n2).established false ∧
    (({ download with artOrScience := .yes } : Act).off91 s91T).established ∧
    (({ manual with artOrScience := .yes } : Act).off91 s91T).established false ∧
    (({ manual with beginsDirectly := .yes, promotes := .no } : Act).attempt s91A3 (f "Inhalt" manual.guide s91A3)).established ∧
    (({ manual with lowGuilt := .yes } : Act).waiver s91A4 (manual.off91 s91A4)).established ∧
    (manual.waiver s91A4 (manual.off91 s91A4)).established false := by
  decide +kernel

private def demo (id description : String) (h : Act) : PackageCase :=
  ⟨"stgb-" ++ id, description, h.findings, none, [],
    ["Vorsatz, Auftrag und Zielrichtung, Sabotagehandlung und Zielobjekte, Vorbereitungs- und Tathandlungen, Öffentlichkeit der Äußerung, Eigenschaft von Gegenstand und Organ, Zweck der Handlung, Freiwilligkeit und Ernsthaftigkeit der Reue, Ermächtigung, geringe Schuld sowie minder schwere Fälle sind festgestellt."]⟩

def cases : List PackageCase := [
  demo "87-standby" "Der Täter hält sich auf Weisung einer ausländischen Stelle bereit, Sabotage zu begehen." agent,
  demo "87-scouting" "Der Täter kundschaftet für einen ausländischen Auftraggeber Sabotageobjekte aus." { agent with standby := .no, scouts := .yes },
  demo "87-means" "Der Täter verwahrt Sabotagemittel für einen ausländischen Auftraggeber." { agent with standby := .no, means := .yes },
  demo "87-depots" "Der Täter richtet ein Lager für Sabotagemittel ein." { agent with standby := .no, depots := .yes },
  demo "87-training" "Der Täter lässt sich zu Sabotagehandlungen schulen." { agent with standby := .no, trained := .yes },
  demo "87-link" "Der Täter hält die Verbindung zwischen dem Sabotageagenten und dem Auftraggeber aufrecht." { agent with standby := .no, linkAgent := .yes },
  demo "87-no-order" "Es fehlt der Auftrag einer Stelle außerhalb des Geltungsbereichs." { agent with foreignOrder := .no },
  demo "87-not-planned" "Die Sabotage soll nicht im Geltungsbereich begangen werden." { agent with plannedSabotage := .no },
  demo "87-no-conduct" "Der Täter vollzieht keine der genannten Handlungen." { agent with standby := .no },
  demo "87-no-aim" "Der Täter setzt sich nicht für Bestrebungen gegen den Bestand der Bundesrepublik ein." { agent with opposes := .no },
  demo "87-norm" "Die Handlung verwirklicht einen der genannten Straftatbestände." agentSabotage,
  demo "87-enterprise" "Die Handlung stört durch Entzug von Energie den Betrieb eines wichtigen Unternehmens." { base with sabEnterprise := .yes, sabDisrupted := .yes, sabEnergy := .yes },
  demo "87-enterprise-thing" "Der Betrieb wird durch Beschädigen einer Betriebssache gestört." { base with sabEnterprise := .yes, sabDisrupted := .yes, sabThing := .yes },
  demo "87-enterprise-undisrupted" "Der Betrieb des wichtigen Unternehmens wird nicht gestört." { base with sabEnterprise := .yes, sabThing := .yes },
  demo "87-regret" "Der Täter gibt sein Verhalten auf und offenbart rechtzeitig sein Wissen einer Dienststelle." agentRegret,
  demo "87-late-disclosure" "Der Täter offenbart sein Wissen zu spät." { agentRegret with disclosesInTime := .no },
  demo "87-involuntary" "Der Täter gibt sein Verhalten nur unter Zwang auf." { agentRegret with voluntary := .no },
  demo "87a-mandate" "Der Täter begeht im Auftrag einer fremden Macht im Inland eine vorsätzliche rechtswidrige Tat." influence,
  demo "87a-heavier" "Die Tat ist in einer anderen Vorschrift mit schwererer Strafe bedroht." { influence with heavierPenalty := .yes },
  demo "87a-no-mandate" "Der Täter handelt ohne Auftrag einer staatlichen Stelle." { influence with stateMandate := .no },
  demo "87a-no-offence" "Der Täter begeht keine Tat im Inland." { influence with domesticOffence := .no },
  demo "87a-sponsor" "Der Täter erteilt einen solchen Auftrag." sponsor,
  demo "87a-sponsor-heavier" "Der Auftraggeber begeht eine mit schwererer Strafe bedrohte Tat." { sponsor with heavierPenalty := .yes },
  demo "88-leader" "Der Rädelsführer legt absichtlich den öffentlichen Verkehr lahm." sabotage,
  demo "88-single" "Der einzelne Täter handelt ohne Gruppe." lone,
  demo "88-telecom" "Der Täter legt eine öffentliche Telekommunikationsanlage lahm." { sabotage with targetPost := .no, targetTelecom := .yes },
  demo "88-supply" "Der Täter unterbricht die öffentliche Wasserversorgung." { sabotage with targetPost := .no, targetSupply := .yes },
  demo "88-security" "Der Täter legt eine Dienststelle der öffentlichen Sicherheit lahm." { sabotage with targetPost := .no, targetSecurity := .yes },
  demo "88-no-leader" "Der Täter ist weder Rädelsführer noch Hintermann noch einzelner Täter." { sabotage with leader := .no },
  demo "88-no-cause" "Der Täter bewirkt die Störung nicht absichtlich." { sabotage with causes := .no },
  demo "88-abroad" "Die Störung tritt nicht im Geltungsbereich ein." { sabotage with inScope := .no },
  demo "88-no-target" "Die Störung betrifft keines der genannten Objekte." { sabotage with targetPost := .no },
  demo "88-no-effect" "Das Objekt wird nicht außer Tätigkeit gesetzt." { sabotage with outOfAction := .no },
  demo "88-no-aim" "Der Täter setzt sich nicht für verfassungsfeindliche Bestrebungen ein." { sabotage with opposes := .no },
  demo "88-attempt" "Der Rädelsführer setzt unmittelbar an, bewirkt die Störung aber nicht." { sabotage with outOfAction := .no, beginsDirectly := .yes },
  demo "89-influence" "Der Täter wirkt planmäßig auf Soldaten ein, um ihre Bereitschaft zum Schutz des Staates zu untergraben." subversion,
  demo "89-no-influence" "Der Täter wirkt nicht auf Angehörige der Bundeswehr oder eines Sicherheitsorgans ein." { subversion with actsOnForces := .no },
  demo "89-no-undermining" "Die Einwirkung zielt nicht darauf, die Bereitschaft zu untergraben." { subversion with undermines := .no },
  demo "89-no-aim" "Der Täter setzt sich nicht für verfassungsfeindliche Bestrebungen ein." { subversion with opposes := .no },
  demo "89-attempt" "Der Täter setzt zur Einwirkung unmittelbar an." { subversion with beginsDirectly := .yes },
  demo "89-low-guilt" "Der Täter handelt mit geringer Schuld." { subversion with lowGuilt := .yes },
  demo "89a-instruct" "Der Täter lässt sich in Sprengstoffherstellung unterweisen, um einen Anschlag zu begehen." terror,
  demo "89a-weapons" "Der Täter stellt Sprengvorrichtungen in der Absicht her, einen Anschlag zu begehen." { terror with instructs := .no, makesWeapons := .yes },
  demo "89a-materials" "Der Täter verschafft sich wesentliche Stoffe für Sprengvorrichtungen." { terror with instructs := .no, obtainsEssentials := .yes },
  demo "89a-departure" "Der Täter reist aus, um sich an einer terroristischen Straftat zu beteiligen." { terror with ownIntent := .no, instructs := .no, departs := .yes },
  demo "89a-entry" "Der Täter reist ein, um eine terroristische Straftat zu begehen." { terror with ownIntent := .no, instructs := .no, enters := .yes },
  demo "89a-contribution" "Der Täter weiß, dass seine Unterweisung einen wirksamen Beitrag zur Tat eines anderen leistet." { terror with ownIntent := .no, contribution := .yes },
  demo "89a-no-intent" "Dem Täter fehlt die Absicht und das Wissen um einen Tatbeitrag." { terror with ownIntent := .no },
  demo "89a-no-offence" "Die vorbereitete Tat ist keine terroristische Straftat der Nummern 1 bis 8." { terror with listedOffence := .no },
  demo "89a-no-purpose" "Die Tat ist nicht bestimmt, die Bevölkerung einzuschüchtern oder eine Behörde zu nötigen." { terror with terrorPurpose := .no },
  demo "89a-no-harm" "Die Tat kann keinen Staat erheblich schädigen." { terror with canHarmState := .no },
  demo "89a-no-act" "Der Täter nimmt keine der genannten Vorbereitungshandlungen vor." { terror with instructs := .no },
  demo "89a-less-severe" "Die Vorbereitung ist ein minder schwerer Fall." { terror with lessSevere := .yes },
  demo "89a-regret" "Der Täter gibt die Vorbereitung auf und wendet die von ihm verursachte Gefahr ab." terrorRegret,
  demo "89a-prevent" "Der Täter verhindert freiwillig die Vollendung der Tat." { terror with voluntary := .yes, preventsCompletion := .yes },
  demo "89a-involuntary" "Der Täter gibt die Vorbereitung nur unter Zwang auf." { terrorRegret with voluntary := .no },
  demo "89a-danger-remains" "Die Gefahr bleibt bestehen." { terrorRegret with dangerAverted := .no },
  demo "89a-effort" "Die Gefahr schwindet ohne Zutun, der Täter bemüht sich freiwillig und ernsthaft." terrorEffort,
  demo "89a-no-effort" "Die Gefahr schwindet ohne Zutun, ein ernsthaftes Bemühen fehlt." { terrorEffort with seriousEffort := .no },
  demo "89a-threat" "Der Täter droht an, eine terroristische Straftat zu begehen." { base with threat := .yes },
  demo "89a-no-threat" "Der Täter droht nichts an." base,
  demo "89b-contact" "Der Täter nimmt zu einer terroristischen Vereinigung Kontakt auf, um sich unterweisen zu lassen." contact,
  demo "89b-professional" "Der Kontakt dient ausschließlich rechtmäßigen beruflichen Pflichten." { contact with professional := .yes },
  demo "89b-no-aim" "Der Täter hat nicht die Absicht, sich unterweisen zu lassen." { contact with aimsInstruct := .no },
  demo "89b-no-contact" "Der Täter nimmt keine Beziehungen zu der Vereinigung auf." { contact with contactsAssoc := .no },
  demo "89b-low-guilt" "Der Täter handelt mit geringer Schuld." { contact with lowGuilt := .yes },
  demo "89c-finance" "Der Täter sammelt Geld in dem Wissen, dass es für einen Anschlag verwendet wird." finance,
  demo "89c-no-knowledge" "Der Täter weiß nicht, wofür das Geld verwendet wird." { finance with knowsFinance := .no },
  demo "89c-no-target" "Das Geld soll keiner terroristischen Straftat dienen." { finance with financeTarget := .no },
  demo "89c-no-collection" "Der Täter sammelt, nimmt entgegen oder stellt nichts zur Verfügung." { finance with collects := .no },
  demo "89c-self" "Der Täter sammelt Geld, um selbst einen Anschlag zu begehen." { finance with knowsFinance := .no, toSelf := .yes },
  demo "90-insult" "Der Täter beschimpft öffentlich den Bundespräsidenten." insultP,
  demo "90-private" "Der Täter äußert sich nur im privaten Gespräch." { insultP with publicForm := .no },
  demo "90-no-insult" "Die Äußerung verunglimpft den Bundespräsidenten nicht." { insultP with insultsPresident := .no },
  demo "90-slander" "Die Äußerung ist eine Verleumdung." { insultP with slander := .yes },
  demo "90-aim" "Der Täter setzt sich durch die Tat für Bestrebungen gegen den Bestand der Bundesrepublik ein." { insultP with opposes := .yes },
  demo "90-less-severe" "Die Tat ist ein minder schwerer Fall." { insultP with lessSevere := .yes },
  demo "90-defamation-188" "Die Voraussetzungen des § 188 liegen vor." { insultP with lessSevere := .yes, art188 := .yes },
  demo "90-authorised" "Der Bundespräsident hat die Ermächtigung zur Verfolgung erteilt." { insultP with authorised := .yes },
  demo "90a-state" "Der Täter beschimpft öffentlich die Bundesrepublik." insultS,
  demo "90a-symbols" "Der Täter verunglimpft öffentlich die Bundesflagge." { insultS with insultsState := .no, insultsSymbols := .yes },
  demo "90a-private" "Die Äußerung ist nicht öffentlich." { insultS with publicForm := .no },
  demo "90a-no-insult" "Die Äußerung beschimpft den Staat nicht." { insultS with insultsState := .no },
  demo "90a-flag" "Der Täter reißt die öffentlich gezeigte Bundesflagge herunter." banner,
  demo "90a-no-flag" "Der Täter entfernt keine öffentlich gezeigte Flagge." { banner with flagObject := .no },
  demo "90a-attempt" "Der Täter setzt zum Entfernen der Flagge an." { banner with removesFlag := .no, beginsDirectly := .yes },
  demo "90a-aim" "Der Täter verunglimpft die Bundesflagge, um die Bundesrepublik zu bekämpfen." { insultS with insultsState := .no, insultsSymbols := .yes, opposes := .yes },
  demo "90b-organ" "Der Täter verunglimpft öffentlich das Verfassungsgericht in einer das Ansehen des Staates gefährdenden Weise." organ,
  demo "90b-no-danger" "Die Verunglimpfung gefährdet das Ansehen des Staates nicht." { organ with endangersStanding := .no },
  demo "90b-no-aim" "Der Täter setzt sich nicht für verfassungsfeindliche Bestrebungen ein." { organ with opposes := .no },
  demo "90b-no-organ" "Die Äußerung betrifft kein Verfassungsorgan." { organ with insultsOrgan := .no },
  demo "90b-authorised" "Das betroffene Verfassungsorgan hat die Ermächtigung erteilt." { organ with authorised := .yes },
  demo "90c-union" "Der Täter verunglimpft öffentlich die Flagge der Europäischen Union." union,
  demo "90c-private" "Die Äußerung ist nicht öffentlich." { union with publicForm := .no },
  demo "90c-no-insult" "Die Flagge oder Hymne wird nicht verunglimpft." { union with insultsEU := .no },
  demo "90c-flag" "Der Täter zerstört eine öffentlich gezeigte Unionsflagge." euBanner,
  demo "90c-no-flag" "Der Täter entfernt keine öffentlich gezeigte Unionsflagge." { euBanner with euFlagObject := .no },
  demo "90c-attempt" "Der Täter setzt zum Beschädigen der Unionsflagge an." { euBanner with removesEUFlag := .no, beginsDirectly := .yes },
  demo "91-manual" "Der Täter verbreitet eine Anleitung zum Bombenbau in einer Weise, die die Bereitschaft zu Anschlägen fördert." manual,
  demo "91-no-guide" "Der Inhalt eignet sich nicht als Anleitung." { manual with guide := .no },
  demo "91-no-promotion" "Der Täter macht den Inhalt niemandem zugänglich." { manual with promotes := .no },
  demo "91-no-fostering" "Die Umstände der Verbreitung sind nicht geeignet, die Bereitschaft zu fördern." { manual with fosters := .no },
  demo "91-science" "Der Täter verbreitet den Inhalt zu wissenschaftlichen Zwecken." { manual with artOrScience := .yes },
  demo "91-reporting" "Der Täter berichtet über Vorgänge des Zeitgeschehens." { manual with reporting := .yes },
  demo "91-duties" "Der Täter handelt ausschließlich in Erfüllung beruflicher Pflichten." { manual with professional := .yes },
  demo "91-download" "Der Täter lädt eine Anleitung herunter, um einen Anschlag zu begehen." download,
  demo "91-no-obtaining" "Der Täter verschafft sich den Inhalt nicht." { download with obtains := .no },
  demo "91-no-purpose" "Der Täter hat nicht den Zweck, eine Straftat zu begehen." { download with toCommit := .no },
  demo "91-science-download" "Der Täter verschafft sich den Inhalt für einen Anschlag und als Forscher." { download with artOrScience := .yes },
  demo "91-attempt" "Der Täter setzt zum Anpreisen der Anleitung unmittelbar an." { manual with beginsDirectly := .yes, promotes := .no },
  demo "91-low-guilt" "Der Täter handelt mit geringer Schuld." { manual with lowGuilt := .yes }
]

end Examples

def package : Package := ⟨"state-protection-two",
  "Verfassungsfeindliche Sabotage, Verunglimpfung und terroristische Vorbereitung nach §§ 87 bis 91 StGB",
  Examples.cases⟩

end GermanLegalLean.StGB.StateProtectionTwo
