import GermanLegalLean.Statutes.StGB.Mitigation

namespace GermanLegalLean.StGB.StateProtection

open BGB (Branch Package PackageCase)
open Mitigation (Range)

-- § 80a
abbrev s80a := "stgb.80a.1.inciting-the-crime-of-aggression"
abbrev s80aT := "stgb.80a.1.punishment-for-inciting-aggression"
-- § 81
abbrev s81H := "stgb.81.1.1.undertaking-by-force-or-threat-of-force"
abbrev s81n1 := "stgb.81.1.1.1.impairing-the-existence-of-the-federation"
abbrev s81n2 := "stgb.81.1.1.2.changing-the-constitutional-order-of-the-basic-law"
abbrev s81T := "stgb.81.1.1.punishment-for-high-treason-against-the-federation"
abbrev s81A2 := "stgb.81.2.1.less-serious-cases-one-to-ten-years"
-- § 82
abbrev s82H := "stgb.82.1.1.undertaking-by-force-or-threat-of-force"
abbrev s82n1 := "stgb.82.1.1.1.annexing-or-separating-state-territory"
abbrev s82n2 := "stgb.82.1.1.2.changing-the-constitutional-order-of-a-state"
abbrev s82T := "stgb.82.1.1.punishment-for-high-treason-against-a-state"
abbrev s82A2 := "stgb.82.2.1.less-serious-cases-six-months-to-five-years"
-- § 83
abbrev s83H1 := "stgb.83.1.1.preparing-a-specific-treasonous-undertaking-against-the-federation"
abbrev s83T1 := "stgb.83.1.1.punishment-for-preparing-treason-against-the-federation"
abbrev s83L1 := "stgb.83.1.1.less-serious-cases-of-preparing-treason-against-the-federation"
abbrev s83H2 := "stgb.83.2.1.preparing-a-specific-treasonous-undertaking-against-a-state"
abbrev s83T2 := "stgb.83.2.1.punishment-for-preparing-treason-against-a-state"
-- § 83a
abbrev s83aH1 := "stgb.83a.1.1.mitigation-or-waiver-for-treason-offences"
abbrev s83aA1a := "stgb.83a.1.1.abandoning-execution-and-averting-the-danger"
abbrev s83aA1b := "stgb.83a.1.1.voluntarily-preventing-completion"
abbrev s83aH2 := "stgb.83a.2.1.same-relief-for-preparing-treason"
abbrev s83aA2a := "stgb.83a.2.1.abandoning-the-plan-and-averting-the-danger"
abbrev s83aA2b := "stgb.83a.2.1.voluntarily-preventing-completion-of-the-preparation"
abbrev s83aA3 := "stgb.83a.3.1.serious-effort-suffices-without-the-offenders-help"
-- § 84
abbrev s84H1 := "stgb.84.1.1.leader-or-instigator-maintaining-a-banned-party"
abbrev s84n1 := "stgb.84.1.1.1.party-declared-unconstitutional"
abbrev s84n2 := "stgb.84.1.1.2.successor-organisation-of-a-banned-party"
abbrev s84T1 := "stgb.84.1.1.punishment-for-continuing-a-banned-party"
abbrev s84A1S2 := "stgb.84.1.2.attempt-is-punishable"
abbrev s84M := "stgb.84.2.1.acting-as-a-member-of-a-banned-party"
abbrev s84U := "stgb.84.2.1.supporting-the-cohesion-or-activity-of-a-banned-party"
abbrev s84T2 := "stgb.84.2.1.punishment-for-membership-or-support"
abbrev s84A3 := "stgb.84.3.1.contravening-a-decision-of-the-constitutional-court"
abbrev s84T3 := "stgb.84.3.1.punishment-for-contravening-a-decision"
abbrev s84A3S2 := "stgb.84.3.2.article-18-proceedings-are-equal"
abbrev s84A4 := "stgb.84.4.1.mitigation-or-waiver-for-minor-participants"
abbrev s84A5a := "stgb.84.5.1.mitigation-or-waiver-for-striving-to-end-the-party"
abbrev s84A5b := "stgb.84.5.1.no-punishment-if-the-goal-is-reached"
-- § 85
abbrev s85H1 := "stgb.85.1.1.leader-or-instigator-maintaining-a-banned-association"
abbrev s85n1 := "stgb.85.1.1.1.successor-of-a-banned-party-established-under-the-parties-act"
abbrev s85n2 := "stgb.85.1.1.2.banned-association-or-its-successor"
abbrev s85T1 := "stgb.85.1.1.punishment-for-maintaining-a-banned-association"
abbrev s85A1S2 := "stgb.85.1.2.attempt-is-punishable"
abbrev s85M := "stgb.85.2.1.acting-as-a-member-of-a-banned-association"
abbrev s85U := "stgb.85.2.1.supporting-the-cohesion-or-activity-of-a-banned-association"
abbrev s85T2 := "stgb.85.2.1.punishment-for-membership-or-support"
abbrev s85A3a := "stgb.85.3.1.mitigation-or-waiver-for-minor-participants"
abbrev s85A3b := "stgb.85.3.1.mitigation-or-waiver-for-striving-to-end-the-association"
abbrev s85A3c := "stgb.85.3.1.no-punishment-if-the-goal-is-reached"
-- § 86
abbrev s86n1 := "stgb.86.1.1.1.propaganda-of-a-banned-party-or-its-successor"
abbrev s86n2 := "stgb.86.1.1.2.propaganda-of-a-banned-association-or-its-successor"
abbrev s86n3 := "stgb.86.1.1.3.propaganda-of-a-foreign-body-acting-for-such-organisations"
abbrev s86n4 := "stgb.86.1.1.4.propaganda-continuing-national-socialist-aims"
abbrev s86H := "stgb.86.1.1.distributing-or-preparing-the-distribution-of-propaganda"
abbrev s86T := "stgb.86.1.1.punishment-for-distributing-propaganda"
abbrev s86A2a := "stgb.86.2.1.propaganda-of-an-organisation-listed-in-the-eu-terrorism-regulation"
abbrev s86A2b := "stgb.86.2.1.distributing-or-preparing-the-distribution-of-such-propaganda"
abbrev s86A3a := "stgb.86.3.1.propaganda-against-the-free-democratic-order"
abbrev s86A3b := "stgb.86.3.2.propaganda-against-the-security-of-a-state"
abbrev s86A4 := "stgb.86.4.1.social-adequacy-clause"
abbrev s86A5 := "stgb.86.5.1.waiver-of-punishment-for-minor-guilt"
-- § 86a
abbrev s86aT := "stgb.86a.1.1.punishment-for-using-symbols-of-banned-organisations"
abbrev s86an1 := "stgb.86a.1.1.1.distributing-or-using-symbols-in-germany"
abbrev s86an2 := "stgb.86a.1.1.2.producing-or-importing-content-showing-a-symbol"
abbrev s86aA2a := "stgb.86a.2.1.flags-badges-uniforms-slogans-and-greetings"
abbrev s86aA2b := "stgb.86a.2.2.confusingly-similar-symbols-are-equal"
abbrev s86aA3a := "stgb.86a.3.1.social-adequacy-clause-applies"
abbrev s86aA3b := "stgb.86a.3.1.waiver-of-punishment-for-minor-guilt"

def upTo (months : Nat) : Range := { maxMonths := months, fineMaxRates := some 360 }
def span (lo hi : Nat) : Range := { minMonths := lo, maxMonths := hi }

/-- Zeitiger Anteil des Strafrahmens des § 81 Abs. 1; daneben droht die lebenslange Freiheitsstrafe. -/
def treason81 : Range := span 120 180

structure Act where
  actor : String
  intent : Evidence := .yes
  inScope : Evidence := .no
  -- § 80a
  publicForm : Evidence := .no
  incitesAggression : Evidence := .no
  -- §§ 81, 82
  undertakes : Evidence := .no
  force : Evidence := .no
  threatForce : Evidence := .no
  impairsFederation : Evidence := .no
  changesFederalOrder : Evidence := .no
  annexesTerritory : Evidence := .no
  changesLandOrder : Evidence := .no
  lessSevere : Evidence := .no
  -- § 83
  prepares : Evidence := .no
  specific : Evidence := .no
  plannedFederal : Evidence := .no
  plannedLand : Evidence := .no
  -- § 83a
  voluntary : Evidence := .no
  givesUp : Evidence := .no
  dangerAverted : Evidence := .no
  preventsCompletion : Evidence := .no
  resultWithoutHelp : Evidence := .no
  seriousEffort : Evidence := .no
  causedDanger : Evidence := .no
  -- §§ 84, 85
  leader : Evidence := .no
  cohesion : Evidence := .no
  partyBanned : Evidence := .no
  partySuccessor : Evidence := .no
  successorGroup : Evidence := .no
  bannedAssoc : Evidence := .no
  successorAssoc : Evidence := .no
  beginsDirectly : Evidence := .no
  memberActive : Evidence := .no
  supports : Evidence := .no
  violates : Evidence := .no
  decisionArt21 : Evidence := .no
  decisionArt18 : Evidence := .no
  enforceableMeasure : Evidence := .no
  lowGuilt : Evidence := .no
  minorRole : Evidence := .no
  endeavours : Evidence := .no
  goalAchieved : Evidence := .no
  -- § 86
  propParty : Evidence := .no
  propAssoc : Evidence := .no
  propForeign : Evidence := .no
  propNazi : Evidence := .no
  annexOrg : Evidence := .no
  contentAgainstOrder : Evidence := .no
  contentAgainstState : Evidence := .no
  spreads : Evidence := .no
  makesAccessible : Evidence := .no
  preparesDistribution : Evidence := .no
  civicEducation : Evidence := .no
  defendsConstitution : Evidence := .no
  artOrScience : Evidence := .no
  researchOrTeaching : Evidence := .no
  reporting : Evidence := .no
  similarPurpose : Evidence := .no
  -- § 86a
  symbolOrg : Evidence := .no
  genuineSymbol : Evidence := .no
  similarSymbol : Evidence := .no
  spreadsSymbol : Evidence := .no
  usesSymbol : Evidence := .no
  producesSymbolContent : Evidence := .no
  deriving Repr

private def f (label : String) (e : Evidence) (src : String) : Guard := Guard.fact label e [src]

def Act.intent3 (h : Act) (s : String) : Guard := f "Vorsatz" h.intent s
def Act.scope (h : Act) (s : String) : Guard := f "Im räumlichen Geltungsbereich dieses Gesetzes" h.inScope s
def Act.volunt (h : Act) (s : String) : Guard := f "Freiwillig" h.voluntary s

-- § 80a
def Act.incite80a (h : Act) (s : String) : Guard := .all [h.intent3 s, h.scope s,
  f "Öffentlich, in einer Versammlung oder durch Verbreiten eines Inhalts" h.publicForm s,
  f "Stachelt zum Verbrechen der Aggression (§ 13 VStGB) auf" h.incitesAggression s]

-- §§ 81, 82
def Act.undertaking (h : Act) (s : String) : Guard := .all [h.intent3 s,
  f "Unternimmt die Tat (Versuch oder Vollendung, § 11 Abs. 1 Nr. 6)" h.undertakes s,
  .any [f "Mit Gewalt" h.force s, f "Durch Drohung mit Gewalt" h.threatForce s]]
def Act.federation81 (h : Act) (s : String) : Guard :=
  f "Beeinträchtigt den Bestand der Bundesrepublik Deutschland" h.impairsFederation s
def Act.order81 (h : Act) (s : String) : Guard :=
  f "Ändert die auf dem Grundgesetz beruhende verfassungsmäßige Ordnung" h.changesFederalOrder s
def Act.core81 (h : Act) (s : String) : Guard := .all [h.undertaking s, .any [h.federation81 s, h.order81 s]]
def Act.territory82 (h : Act) (s : String) : Guard :=
  f "Gliedert ein Land oder Landesteil einem anderen Land ein oder trennt einen Landesteil ab" h.annexesTerritory s
def Act.order82 (h : Act) (s : String) : Guard :=
  f "Ändert die auf der Landesverfassung beruhende verfassungsmäßige Ordnung" h.changesLandOrder s
def Act.core82 (h : Act) (s : String) : Guard := .all [h.undertaking s, .any [h.territory82 s, h.order82 s]]
def Act.lessSevereCase (h : Act) (s : String) (core : Guard) : Guard :=
  .all [core, f "Minder schwerer Fall" h.lessSevere s]

-- § 83
def Act.prepare83 (h : Act) (s : String) : Guard := .all [h.intent3 s,
  f "Bereitet vor" h.prepares s, f "Bestimmtes Unternehmen" h.specific s]
def Act.federal83 (h : Act) (s : String) : Guard := .all [h.prepare83 s,
  f "Unternehmen ist hochverräterisch gegen den Bund (§ 81)" h.plannedFederal s]
def Act.land83 (h : Act) (s : String) : Guard := .all [h.prepare83 s,
  f "Unternehmen ist hochverräterisch gegen ein Land (§ 82)" h.plannedLand s]

-- § 83a
def Act.effort83a (h : Act) (s : String) : Guard := .all [
  f "Gefahr ohne Zutun des Täters abgewendet oder gemindert oder Vollendung verhindert" h.resultWithoutHelp s,
  h.volunt s, f "Ernsthaftes Bemühen" h.seriousEffort s]
def Act.abandonAvert83a1 (h : Act) (s : String) : Guard := .all [h.volunt s,
  f "Gibt die weitere Ausführung der Tat auf" h.givesUp s,
  .any [f "Wendet die erkannte Gefahr weiterer Ausführung ab oder mindert sie wesentlich" h.dangerAverted s,
    h.effort83a s]]
def Act.prevent83a (h : Act) (s : String) : Guard := .all [h.volunt s,
  .any [f "Verhindert die Vollendung der Tat" h.preventsCompletion s, h.effort83a s]]
def Act.abandonAvert83a2 (h : Act) (s : String) : Guard := .all [h.volunt s,
  f "Gibt sein Vorhaben auf" h.givesUp s,
  f "Gefahr ist von ihm verursacht und erkannt" h.causedDanger s,
  .any [f "Wendet die Gefahr weiterer Vorbereitung oder Ausführung ab oder mindert sie wesentlich" h.dangerAverted s,
    h.effort83a s]]
def Act.relief83a1 (h : Act) (s : String) : Guard := .all [.any [h.core81 s, h.core82 s],
  .any [h.abandonAvert83a1 s, h.prevent83a s]]
def Act.relief83a2 (h : Act) (s : String) : Guard := .all [.any [h.federal83 s, h.land83 s],
  .any [h.abandonAvert83a2 s, h.prevent83a s]]

-- §§ 84, 85
def Act.leading (h : Act) (s : String) : Guard :=
  .all [h.intent3 s, f "Rädelsführer oder Hintermann" h.leader s, h.scope s]
def Act.maintain (h : Act) (s : String) : Guard :=
  .all [h.leading s, f "Hält den organisatorischen Zusammenhalt aufrecht" h.cohesion s]
def Act.attempt (h : Act) (s : String) (g : Guard) : Guard :=
  .all [h.leading s, f "Setzt unmittelbar zum Aufrechterhalten an" h.beginsDirectly s, g]
def Act.member (h : Act) (s : String) (g : Guard) : Guard :=
  .all [f "Betätigt sich als Mitglied" h.memberActive s, g]
def Act.support (h : Act) (s : String) (g : Guard) : Guard :=
  .all [f "Unterstützt den organisatorischen Zusammenhalt oder die weitere Betätigung" h.supports s, g]
def Act.membership (h : Act) (s : String) (g : Guard) : Guard :=
  .all [h.intent3 s, .any [h.member s g, h.support s g]]
def Act.minor (h : Act) (s : String) (cases : Guard) : Guard :=
  .all [cases, f "Schuld gering" h.lowGuilt s, f "Mitwirkung von untergeordneter Bedeutung" h.minorRole s]
def Act.relief (h : Act) (s : String) (cases : Guard) : Guard := .all [cases, h.volunt s,
  f "Ernsthaftes Bemühen" h.seriousEffort s,
  f "Bemüht sich, das Fortbestehen der Partei oder Vereinigung zu verhindern" h.endeavours s]
def Act.immune (h : Act) (s : String) (cases : Guard) : Guard :=
  .all [h.relief s cases, f "Ziel erreicht oder ohne sein Bemühen erreicht" h.goalAchieved s]

-- § 84
def Act.nr184 (h : Act) (s : String) : Guard :=
  f "Vom Bundesverfassungsgericht für verfassungswidrig erklärte Partei" h.partyBanned s
def Act.nr284 (h : Act) (s : String) : Guard :=
  f "Partei, von der das Bundesverfassungsgericht festgestellt hat, dass sie Ersatzorganisation einer verbotenen Partei ist" h.partySuccessor s
def Act.party84 (h : Act) (s : String) : Guard := .any [h.nr184 s, h.nr284 s]
def Act.core84 (h : Act) (s : String) : Guard := .all [h.maintain s, h.party84 s]
def Act.attempt84 (h : Act) (s : String) : Guard := h.attempt s (h.party84 s)
def Act.membership84 (h : Act) (s : String) : Guard := h.membership s (h.party84 s)
def Act.contravene84 (h : Act) (s : String) : Guard := f "Handelt einer Entscheidung oder Maßnahme zuwider" h.violates s
def Act.decision84 (h : Act) (s : String) : Guard :=
  f "Andere Sachentscheidung des Bundesverfassungsgerichts nach Art. 21 Abs. 2 GG oder § 33 Abs. 2 ParteiG" h.decisionArt21 s
def Act.measure84 (h : Act) (s : String) : Guard :=
  f "Vollziehbare Maßnahme im Vollzug einer solchen Sachentscheidung" h.enforceableMeasure s
def Act.act84a3 (h : Act) (s : String) : Guard := .all [h.contravene84 s, .any [h.decision84 s, h.measure84 s]]
def Act.contempt84 (h : Act) (s : String) : Guard := .all [h.intent3 s, h.contravene84 s,
  .any [h.decision84 s, f "Sachentscheidung im Verfahren nach Art. 18 GG" h.decisionArt18 s, h.measure84 s]]
def Act.art18Equal84 (h : Act) (s : String) : Guard := .all [h.contravene84 s,
  f "Sachentscheidung im Verfahren nach Art. 18 GG" h.decisionArt18 s]
def Act.cases84 (h : Act) (s : String) : Guard := .any [h.core84 s, h.membership84 s, h.contempt84 s]
def Act.minor84 (h : Act) (s : String) : Guard :=
  h.minor s (.any [h.attempt84 s, h.membership84 s, h.contempt84 s])
def Act.relief84 (h : Act) (s : String) : Guard := h.relief s (h.cases84 s)
def Act.immune84 (h : Act) (s : String) : Guard := h.immune s (h.cases84 s)

-- § 85
def Act.nr185 (h : Act) (s : String) : Guard :=
  f "Partei oder Vereinigung, deren Eigenschaft als Ersatzorganisation einer verbotenen Partei nach § 33 Abs. 3 ParteiG unanfechtbar feststeht" h.successorGroup s
def Act.nr285 (h : Act) (s : String) : Guard := .any [
  f "Unanfechtbar verbotene Vereinigung (gegen die verfassungsmäßige Ordnung oder den Gedanken der Völkerverständigung)" h.bannedAssoc s,
  f "Unanfechtbar festgestellte Ersatzorganisation einer solchen Vereinigung" h.successorAssoc s]
def Act.group85 (h : Act) (s : String) : Guard := .any [h.nr185 s, h.nr285 s]
def Act.core85 (h : Act) (s : String) : Guard := .all [h.maintain s, h.group85 s]
def Act.attempt85 (h : Act) (s : String) : Guard := h.attempt s (h.group85 s)
def Act.membership85 (h : Act) (s : String) : Guard := h.membership s (h.group85 s)
def Act.cases85 (h : Act) (s : String) : Guard := .any [h.core85 s, h.membership85 s]
def Act.minor85 (h : Act) (s : String) : Guard := h.minor s (.any [h.attempt85 s, h.membership85 s])
def Act.relief85 (h : Act) (s : String) : Guard := h.relief s (h.cases85 s)
def Act.immune85 (h : Act) (s : String) : Guard := h.immune s (h.cases85 s)

-- § 86
def Act.prop1 (h : Act) (s : String) : Guard :=
  f "Propagandamittel einer für verfassungswidrig erklärten Partei oder ihrer Ersatzorganisation" h.propParty s
def Act.prop2 (h : Act) (s : String) : Guard :=
  f "Propagandamittel einer unanfechtbar verbotenen Vereinigung oder ihrer Ersatzorganisation" h.propAssoc s
def Act.prop3 (h : Act) (s : String) : Guard :=
  f "Propagandamittel einer ausländischen Regierung, Vereinigung oder Einrichtung für die Zwecke dieser Organisationen" h.propForeign s
def Act.prop4 (h : Act) (s : String) : Guard :=
  f "Inhalt, der dazu bestimmt ist, Bestrebungen einer ehemaligen nationalsozialistischen Organisation fortzusetzen" h.propNazi s
def Act.prop86 (h : Act) (s : String) : Guard := .any [h.prop1 s, h.prop2 s, h.prop3 s, h.prop4 s]
def Act.handling86 (h : Act) (s : String) : Guard := .any [
  f "Verbreitet im Inland" h.spreads s, f "Macht der Öffentlichkeit zugänglich" h.makesAccessible s,
  f "Stellt zur Verbreitung her, hält vorrätig, führt ein oder aus" h.preparesDistribution s]
def Act.order86 (h : Act) (s : String) : Guard :=
  f "Inhalt gegen die freiheitliche demokratische Grundordnung oder den Gedanken der Völkerverständigung gerichtet" h.contentAgainstOrder s
def Act.state86 (h : Act) (s : String) : Guard :=
  f "Inhalt gegen Bestand oder Sicherheit eines Staates, einer internationalen Organisation oder gegen Verfassungsgrundsätze der Bundesrepublik gerichtet" h.contentAgainstState s
def Act.annex86 (h : Act) (s : String) : Guard :=
  f "Propagandamittel einer im Anhang der Durchführungsverordnung (EU) 2021/138 aufgeführten Organisation" h.annexOrg s
def Act.purpose (h : Act) (s : String) : Guard := .any [
  f "Staatsbürgerliche Aufklärung" h.civicEducation s,
  f "Abwehr verfassungswidriger Bestrebungen" h.defendsConstitution s,
  f "Kunst oder Wissenschaft" h.artOrScience s,
  f "Forschung oder Lehre" h.researchOrTeaching s,
  f "Berichterstattung über Vorgänge des Zeitgeschehens oder der Geschichte" h.reporting s,
  f "Ähnliche Zwecke" h.similarPurpose s]
def Act.base86a1 (h : Act) (s : String) : Guard := .all [h.intent3 s, h.prop86 s, h.order86 s, h.handling86 s]
def Act.base86a2 (h : Act) (s : String) : Guard := .all [h.intent3 s, h.annex86 s, h.state86 s, h.handling86 s]
def Act.off86a1 (h : Act) (s : String) : Guard := .all [h.base86a1 s, .neg (h.purpose s)]
def Act.off86a2 (h : Act) (s : String) : Guard := .all [h.base86a2 s, .neg (h.purpose s)]
def Act.excluded86 (h : Act) (s : String) : Guard := .all [.any [h.base86a1 s, h.base86a2 s], h.purpose s]
def Act.waiver86 (h : Act) (s : String) : Guard :=
  .all [.any [h.off86a1 s, h.off86a2 s], f "Schuld gering" h.lowGuilt s]

-- § 86a
def Act.org86a (h : Act) (s : String) : Guard :=
  f "Kennzeichen einer in § 86 Abs. 1 Nr. 1, 2 und 4 oder Abs. 2 bezeichneten Partei oder Vereinigung" h.symbolOrg s
def Act.genuine86a (h : Act) (s : String) : Guard :=
  f "Kennzeichen (namentlich Fahnen, Abzeichen, Uniformstücke, Parolen, Grußformen)" h.genuineSymbol s
def Act.similar86a (h : Act) (s : String) : Guard :=
  f "Zum Verwechseln ähnliches Kennzeichen" h.similarSymbol s
def Act.symbol86a (h : Act) (s : String) : Guard := .all [h.org86a s, .any [h.genuine86a s, h.similar86a s]]
def Act.use86a (h : Act) (s : String) : Guard := .all [h.scope s, h.symbol86a s,
  .any [f "Verbreitet das Kennzeichen" h.spreadsSymbol s,
    f "Verwendet es öffentlich, in einer Versammlung oder in einem verbreiteten Inhalt" h.usesSymbol s]]
def Act.produce86a (h : Act) (s : String) : Guard := .all [h.symbol86a s,
  f "Stellt einen Inhalt mit Kennzeichen zur Verbreitung oder Verwendung her, hält ihn vorrätig, führt ihn ein oder aus" h.producesSymbolContent s]
def Act.punishable86a (h : Act) (s : String) : Guard :=
  .all [h.intent3 s, .any [h.use86a s, h.produce86a s], .neg (h.purpose s)]
def Act.excluded86a (h : Act) (s : String) : Guard :=
  .all [h.intent3 s, .any [h.use86a s, h.produce86a s], h.purpose s]
def Act.waiver86a (h : Act) (s : String) : Guard :=
  .all [h.punishable86a s, f "Schuld gering" h.lowGuilt s]

def Act.findings (h : Act) : List (Branch String) :=
  let b := fun (id src : String) (out : String) (g : Guard) => (⟨id, [src], h.actor, out, g, none⟩ : Branch String)
  let t := fun (name : String) (r : Range) => s!"{name}: {r.text}"
  let relief := fun (r : Range) => s!"Milderung nach § 49 Abs. 2 ({(Mitigation.discretionary r).text}) oder Absehen von Strafe möglich"
  [b "stgb-80a-1" s80a "Aufstacheln zum Verbrechen der Aggression im Geltungsbereich" (h.incite80a s80a),
   b "stgb-80a-t" s80aT (t "Aufstacheln zum Verbrechen der Aggression" (span 3 60)) (h.incite80a s80aT),
   b "stgb-81-1-h" s81H "Unternehmen mit Gewalt oder Drohung mit Gewalt" (h.undertaking s81H),
   b "stgb-81-1-1" s81n1 "Beeinträchtigung des Bestands der Bundesrepublik" (h.federation81 s81n1),
   b "stgb-81-1-2" s81n2 "Änderung der verfassungsmäßigen Ordnung des Grundgesetzes" (h.order81 s81n2),
   b "stgb-81-1-t" s81T s!"Hochverrat gegen den Bund: lebenslange Freiheitsstrafe oder {treason81.text}" (h.core81 s81T),
   b "stgb-81-2" s81A2 (t "Minder schwerer Fall des Hochverrats gegen den Bund" (span 12 120))
     (h.lessSevereCase s81A2 (h.core81 s81A2)),
   b "stgb-82-1-h" s82H "Unternehmen mit Gewalt oder Drohung mit Gewalt" (h.undertaking s82H),
   b "stgb-82-1-1" s82n1 "Einverleibung oder Abtrennung von Landesgebiet" (h.territory82 s82n1),
   b "stgb-82-1-2" s82n2 "Änderung der verfassungsmäßigen Ordnung eines Landes" (h.order82 s82n2),
   b "stgb-82-1-t" s82T (t "Hochverrat gegen ein Land" (span 12 120)) (h.core82 s82T),
   b "stgb-82-2" s82A2 (t "Minder schwerer Fall des Hochverrats gegen ein Land" (span 6 60))
     (h.lessSevereCase s82A2 (h.core82 s82A2)),
   b "stgb-83-1-h" s83H1 "Vorbereiten eines bestimmten hochverräterischen Unternehmens gegen den Bund" (h.federal83 s83H1),
   b "stgb-83-1-t" s83T1 (t "Vorbereitung eines hochverräterischen Unternehmens gegen den Bund" (span 12 120)) (h.federal83 s83T1),
   b "stgb-83-1-l" s83L1 (t "Minder schwerer Fall der Vorbereitung gegen den Bund" (span 12 60))
     (h.lessSevereCase s83L1 (h.federal83 s83L1)),
   b "stgb-83-2-h" s83H2 "Vorbereiten eines bestimmten hochverräterischen Unternehmens gegen ein Land" (h.land83 s83H2),
   b "stgb-83-2-t" s83T2 (t "Vorbereitung eines hochverräterischen Unternehmens gegen ein Land" (span 3 60)) (h.land83 s83T2),
   b "stgb-83a-1-h" s83aH1 (s!"Tätige Reue bei Hochverrat: {relief treason81} (§ 82: {relief (span 12 120)})") (h.relief83a1 s83aH1),
   b "stgb-83a-1-a" s83aA1a "Aufgeben der weiteren Ausführung und Abwenden der Gefahr" (h.abandonAvert83a1 s83aA1a),
   b "stgb-83a-1-b" s83aA1b "Freiwilliges Verhindern der Vollendung" (h.prevent83a s83aA1b),
   b "stgb-83a-2-h" s83aH2 (s!"Tätige Reue bei der Vorbereitung: {relief (span 12 120)}") (h.relief83a2 s83aH2),
   b "stgb-83a-2-a" s83aA2a "Aufgeben des Vorhabens und Abwenden der verursachten Gefahr" (h.abandonAvert83a2 s83aA2a),
   b "stgb-83a-2-b" s83aA2b "Freiwilliges Verhindern der Vollendung" (h.prevent83a s83aA2b),
   b "stgb-83a-3" s83aA3 "Freiwilliges und ernsthaftes Bemühen genügt" (h.effort83a s83aA3),
   b "stgb-84-1-h" s84H1 "Rädelsführer oder Hintermann hält den Zusammenhalt aufrecht" (h.maintain s84H1),
   b "stgb-84-1-1" s84n1 "Vom Bundesverfassungsgericht für verfassungswidrig erklärte Partei" (h.nr184 s84n1),
   b "stgb-84-1-2" s84n2 "Ersatzorganisation einer verbotenen Partei" (h.nr284 s84n2),
   b "stgb-84-1-t" s84T1 (t "Fortführung einer für verfassungswidrig erklärten Partei" (span 3 60)) (h.core84 s84T1),
   b "stgb-84-1-s2" s84A1S2 "Versuch der Fortführung ist strafbar" (h.attempt84 s84A1S2),
   b "stgb-84-2-m" s84M "Betätigung als Mitglied einer solchen Partei" (h.member s84M (h.party84 s84M)),
   b "stgb-84-2-u" s84U "Unterstützen des Zusammenhalts oder der weiteren Betätigung" (h.support s84U (h.party84 s84U)),
   b "stgb-84-2-t" s84T2 (t "Mitgliedschaft oder Unterstützung" (upTo 60)) (h.membership84 s84T2),
   b "stgb-84-3-a" s84A3 "Zuwiderhandeln gegen eine Sachentscheidung oder vollziehbare Maßnahme" (h.act84a3 s84A3),
   b "stgb-84-3-t" s84T3 (t "Zuwiderhandeln gegen Entscheidungen des Bundesverfassungsgerichts" (upTo 60)) (h.contempt84 s84T3),
   b "stgb-84-3-s2" s84A3S2 "Verfahren nach Artikel 18 des Grundgesetzes steht gleich" (h.art18Equal84 s84A3S2),
   b "stgb-84-4" s84A4 "Milderung oder Absehen von Strafe bei geringer Schuld und untergeordneter Mitwirkung"
     (h.minor84 s84A4),
   b "stgb-84-5-a" s84A5a "Milderung oder Absehen von Strafe bei freiwilligem und ernsthaftem Bemühen"
     (h.relief84 s84A5a),
   b "stgb-84-5-b" s84A5b "Keine Strafe, wenn das Ziel erreicht wird" (h.immune84 s84A5b),
   b "stgb-85-1-h" s85H1 "Rädelsführer oder Hintermann hält den Zusammenhalt aufrecht" (h.maintain s85H1),
   b "stgb-85-1-1" s85n1 "Ersatzorganisation einer verbotenen Partei nach § 33 Abs. 3 ParteiG" (h.nr185 s85n1),
   b "stgb-85-1-2" s85n2 "Verbotene Vereinigung oder ihre Ersatzorganisation" (h.nr285 s85n2),
   b "stgb-85-1-t" s85T1 (t "Verstoß gegen ein Vereinigungsverbot" (upTo 60)) (h.core85 s85T1),
   b "stgb-85-1-s2" s85A1S2 "Versuch des Verstoßes ist strafbar" (h.attempt85 s85A1S2),
   b "stgb-85-2-m" s85M "Betätigung als Mitglied einer solchen Partei oder Vereinigung" (h.member s85M (h.group85 s85M)),
   b "stgb-85-2-u" s85U "Unterstützen des Zusammenhalts oder der weiteren Betätigung" (h.support s85U (h.group85 s85U)),
   b "stgb-85-2-t" s85T2 (t "Mitgliedschaft oder Unterstützung" (upTo 36)) (h.membership85 s85T2),
   b "stgb-85-3-a" s85A3a "§ 84 Abs. 4: Milderung oder Absehen bei geringer Schuld und untergeordneter Mitwirkung"
     (h.minor85 s85A3a),
   b "stgb-85-3-b" s85A3b "§ 84 Abs. 5 Halbsatz 1: Milderung oder Absehen bei freiwilligem und ernsthaftem Bemühen"
     (h.relief85 s85A3b),
   b "stgb-85-3-c" s85A3c "§ 84 Abs. 5 Halbsatz 2: Keine Strafe, wenn das Ziel erreicht wird"
     (h.immune85 s85A3c),
   b "stgb-86-1-1" s86n1 "Propagandamittel einer verbotenen Partei" (h.prop1 s86n1),
   b "stgb-86-1-2" s86n2 "Propagandamittel einer verbotenen Vereinigung" (h.prop2 s86n2),
   b "stgb-86-1-3" s86n3 "Propagandamittel einer ausländischen Stelle für diese Organisationen" (h.prop3 s86n3),
   b "stgb-86-1-4" s86n4 "Inhalt zur Fortsetzung nationalsozialistischer Bestrebungen" (h.prop4 s86n4),
   b "stgb-86-1-h" s86H "Verbreiten, Zugänglichmachen oder Herstellen zur Verbreitung" (h.handling86 s86H),
   b "stgb-86-1-t" s86T (t "Verbreiten von Propagandamitteln" (upTo 36)) (h.off86a1 s86T),
   b "stgb-86-2-a" s86A2a (t "Propagandamittel einer Organisation nach der EU-Terrorliste" (upTo 36)) (h.off86a2 s86A2a),
   b "stgb-86-2-b" s86A2b "Verbreiten, Zugänglichmachen oder Herstellen zur Verbreitung" (h.handling86 s86A2b),
   b "stgb-86-3-a" s86A3a "Inhalt gegen die freiheitliche demokratische Grundordnung gerichtet" (h.order86 s86A3a),
   b "stgb-86-3-b" s86A3b "Inhalt gegen Bestand oder Sicherheit eines Staates gerichtet" (h.state86 s86A3b),
   b "stgb-86-4" s86A4 "Sozialadäquanzklausel: Tatbestand ausgeschlossen" (h.excluded86 s86A4),
   b "stgb-86-5" s86A5 "Absehen von Strafe bei geringer Schuld möglich" (h.waiver86 s86A5),
   b "stgb-86a-1-t" s86aT (t "Verwenden von Kennzeichen verbotener Organisationen" (upTo 36)) (h.punishable86a s86aT),
   b "stgb-86a-1-1" s86an1 "Verbreiten oder Verwenden von Kennzeichen im Inland" (h.use86a s86an1),
   b "stgb-86a-1-2" s86an2 "Herstellen, Vorrätighalten, Ein- oder Ausführen eines Inhalts mit Kennzeichen" (h.produce86a s86an2),
   b "stgb-86a-2-1" s86aA2a "Kennzeichen sind namentlich Fahnen, Abzeichen, Uniformstücke, Parolen und Grußformen" (h.genuine86a s86aA2a),
   b "stgb-86a-2-2" s86aA2b "Zum Verwechseln ähnliche Kennzeichen stehen gleich" (h.similar86a s86aA2b),
   b "stgb-86a-3-a" s86aA3a "Sozialadäquanzklausel: Tatbestand ausgeschlossen" (h.excluded86a s86aA3a),
   b "stgb-86a-3-b" s86aA3b "Absehen von Strafe bei geringer Schuld möglich" (h.waiver86a s86aA3b)]


namespace Examples

def base : Act := { actor := "Anna Meier" }
def incite : Act := { base with inScope := .yes, publicForm := .yes, incitesAggression := .yes }
def coup : Act := { base with undertakes := .yes, force := .yes, impairsFederation := .yes }
def coupLess : Act := { coup with lessSevere := .yes }
def landCoup : Act := { base with undertakes := .yes, threatForce := .yes, annexesTerritory := .yes }
def landCoupLess : Act := { landCoup with lessSevere := .yes }
def plot : Act := { base with prepares := .yes, specific := .yes, plannedFederal := .yes }
def plotLess : Act := { plot with lessSevere := .yes }
def landPlot : Act := { base with prepares := .yes, specific := .yes, plannedLand := .yes }
def regret : Act := { coup with voluntary := .yes, givesUp := .yes, dangerAverted := .yes }
def effortCase : Act := { coup with voluntary := .yes, givesUp := .yes, resultWithoutHelp := .yes, seriousEffort := .yes }
def plotRegret : Act := { plot with voluntary := .yes, givesUp := .yes, causedDanger := .yes, dangerAverted := .yes }
def chief : Act := { base with inScope := .yes, leader := .yes, cohesion := .yes, partyBanned := .yes }
def joiner : Act := { base with memberActive := .yes, partyBanned := .yes }
def defiance : Act := { base with violates := .yes, decisionArt21 := .yes }
def reformed : Act := { joiner with voluntary := .yes, seriousEffort := .yes, endeavours := .yes }
def chief85 : Act := { base with inScope := .yes, leader := .yes, cohesion := .yes, successorGroup := .yes }
def joiner85 : Act := { base with memberActive := .yes, bannedAssoc := .yes }
def leaflet : Act := { base with propParty := .yes, contentAgainstOrder := .yes, spreads := .yes }
def listed : Act := { base with annexOrg := .yes, contentAgainstState := .yes, spreads := .yes }
def emblem : Act := { base with inScope := .yes, symbolOrg := .yes, genuineSymbol := .yes, spreadsSymbol := .yes }

theorem incitement_and_high_treason_need_every_element :
    (incite.incite80a s80aT).established ∧
    (({ incite with publicForm := .no } : Act).incite80a s80aT).established false ∧
    (({ incite with inScope := .no } : Act).incite80a s80aT).established false ∧
    (({ incite with incitesAggression := .no } : Act).incite80a s80aT).established false ∧
    (({ incite with intent := .no } : Act).incite80a s80aT).established false ∧
    (coup.core81 s81T).established ∧
    (({ coup with impairsFederation := .no, changesFederalOrder := .yes } : Act).core81 s81T).established ∧
    (({ coup with force := .no, threatForce := .yes } : Act).core81 s81T).established ∧
    (({ coup with undertakes := .no } : Act).core81 s81T).established false ∧
    (({ coup with force := .no } : Act).core81 s81T).established false ∧
    (({ coup with impairsFederation := .no } : Act).core81 s81T).established false ∧
    (coupLess.lessSevereCase s81A2 (coupLess.core81 s81A2)).established ∧
    (coup.lessSevereCase s81A2 (coup.core81 s81A2)).established false ∧
    (landCoup.core82 s82T).established ∧
    (({ landCoup with annexesTerritory := .no, changesLandOrder := .yes } : Act).core82 s82T).established ∧
    (({ landCoup with annexesTerritory := .no } : Act).core82 s82T).established false ∧
    (({ landCoup with threatForce := .no } : Act).core82 s82T).established false ∧
    (coup.core82 s82T).established false ∧
    (landCoupLess.lessSevereCase s82A2 (landCoupLess.core82 s82A2)).established ∧
    (landCoup.lessSevereCase s82A2 (landCoup.core82 s82A2)).established false := by
  decide +kernel

theorem preparation_and_active_repentance_need_every_element :
    (plot.federal83 s83T1).established ∧ (landPlot.land83 s83T2).established ∧
    (plotLess.lessSevereCase s83L1 (plotLess.federal83 s83L1)).established ∧
    (plot.lessSevereCase s83L1 (plot.federal83 s83L1)).established false ∧
    (plot.land83 s83T2).established false ∧ (landPlot.federal83 s83T1).established false ∧
    (({ plot with specific := .no } : Act).federal83 s83T1).established false ∧
    (({ plot with prepares := .no } : Act).federal83 s83T1).established false ∧
    (({ plot with intent := .no } : Act).federal83 s83T1).established false ∧
    (regret.relief83a1 s83aH1).established ∧
    (({ regret with givesUp := .no, dangerAverted := .no, preventsCompletion := .yes } : Act).relief83a1 s83aH1).established ∧
    (effortCase.relief83a1 s83aH1).established ∧
    ((effortCase.effort83a s83aA3)).established ∧
    (({ effortCase with seriousEffort := .no } : Act).effort83a s83aA3).established false ∧
    (({ regret with voluntary := .no } : Act).relief83a1 s83aH1).established false ∧
    (({ regret with dangerAverted := .no } : Act).relief83a1 s83aH1).established false ∧
    (({ regret with givesUp := .no } : Act).relief83a1 s83aH1).established false ∧
    (plotRegret.relief83a2 s83aH2).established ∧
    (({ plotRegret with causedDanger := .no } : Act).relief83a2 s83aH2).established false ∧
    (({ plotRegret with plannedFederal := .no } : Act).relief83a2 s83aH2).established false ∧
    (({ plotRegret with voluntary := .no } : Act).relief83a2 s83aH2).established false := by
  decide +kernel

theorem party_and_association_continuation_need_leader_object_and_reliefs :
    (chief.core84 s84T1).established ∧
    (({ chief with partyBanned := .no, partySuccessor := .yes } : Act).core84 s84T1).established ∧
    (({ chief with leader := .no } : Act).core84 s84T1).established false ∧
    (({ chief with cohesion := .no } : Act).core84 s84T1).established false ∧
    (({ chief with partyBanned := .no } : Act).core84 s84T1).established false ∧
    (({ chief with inScope := .no } : Act).core84 s84T1).established false ∧
    (({ chief with cohesion := .no, beginsDirectly := .yes } : Act).attempt84 s84A1S2).established ∧
    (chief.attempt84 s84A1S2).established false ∧
    (joiner.membership84 s84T2).established ∧
    (({ joiner with memberActive := .no, supports := .yes } : Act).membership84 s84T2).established ∧
    (({ joiner with partyBanned := .no } : Act).membership84 s84T2).established false ∧
    (({ joiner with memberActive := .no } : Act).membership84 s84T2).established false ∧
    (defiance.contempt84 s84T3).established ∧
    (({ defiance with decisionArt21 := .no, decisionArt18 := .yes } : Act).contempt84 s84T3).established ∧
    (({ defiance with decisionArt21 := .no, enforceableMeasure := .yes } : Act).contempt84 s84T3).established ∧
    (({ defiance with violates := .no } : Act).contempt84 s84T3).established false ∧
    (({ defiance with decisionArt21 := .no } : Act).contempt84 s84T3).established false ∧
    (({ defiance with decisionArt21 := .no, decisionArt18 := .yes } : Act).art18Equal84 s84A3S2).established ∧
    (defiance.art18Equal84 s84A3S2).established false ∧
    (({ joiner with lowGuilt := .yes, minorRole := .yes } : Act).minor84 s84A4).established ∧
    (({ joiner with lowGuilt := .yes } : Act).minor84 s84A4).established false ∧
    (reformed.relief84 s84A5a).established ∧
    (({ reformed with goalAchieved := .yes } : Act).immune84 s84A5b).established ∧
    (({ reformed with voluntary := .no } : Act).relief84 s84A5a).established false ∧
    (({ reformed with endeavours := .no } : Act).relief84 s84A5a).established false ∧
    (reformed.immune84 s84A5b).established false ∧
    (chief85.core85 s85T1).established ∧
    (({ chief85 with successorGroup := .no, successorAssoc := .yes } : Act).core85 s85T1).established ∧
    (({ chief85 with successorGroup := .no } : Act).core85 s85T1).established false ∧
    (chief.core85 s85T1).established false ∧
    (({ chief85 with cohesion := .no, beginsDirectly := .yes } : Act).attempt85 s85A1S2).established ∧
    (joiner85.membership85 s85T2).established ∧
    (({ joiner85 with bannedAssoc := .no } : Act).membership85 s85T2).established false ∧
    (({ joiner85 with lowGuilt := .yes, minorRole := .yes } : Act).minor85 s85A3a).established ∧
    (({ joiner85 with voluntary := .yes, seriousEffort := .yes, endeavours := .yes, goalAchieved := .yes } : Act).immune85 s85A3c).established := by
  decide +kernel

theorem propaganda_needs_object_content_handling_and_no_privileged_purpose :
    (leaflet.off86a1 s86T).established ∧
    (({ leaflet with propParty := .no, propAssoc := .yes } : Act).off86a1 s86T).established ∧
    (({ leaflet with propParty := .no, propForeign := .yes } : Act).off86a1 s86T).established ∧
    (({ leaflet with propParty := .no, propNazi := .yes } : Act).off86a1 s86T).established ∧
    (({ leaflet with spreads := .no, makesAccessible := .yes } : Act).off86a1 s86T).established ∧
    (({ leaflet with propParty := .no } : Act).off86a1 s86T).established false ∧
    (({ leaflet with contentAgainstOrder := .no } : Act).off86a1 s86T).established false ∧
    (({ leaflet with spreads := .no } : Act).off86a1 s86T).established false ∧
    (({ leaflet with intent := .no } : Act).off86a1 s86T).established false ∧
    (({ leaflet with artOrScience := .yes } : Act).off86a1 s86T).established false ∧
    (({ leaflet with reporting := .yes } : Act).excluded86 s86A4).established ∧
    (leaflet.excluded86 s86A4).established false ∧
    (listed.off86a2 s86A2a).established ∧
    (({ listed with contentAgainstState := .no } : Act).off86a2 s86A2a).established false ∧
    (({ listed with annexOrg := .no } : Act).off86a2 s86A2a).established false ∧
    (leaflet.off86a2 s86A2a).established false ∧
    (({ listed with civicEducation := .yes } : Act).off86a2 s86A2a).established false ∧
    (({ listed with civicEducation := .yes } : Act).excluded86 s86A4).established ∧
    (({ leaflet with lowGuilt := .yes } : Act).waiver86 s86A5).established ∧
    (leaflet.waiver86 s86A5).established false ∧
    (({ leaflet with lowGuilt := .yes, similarPurpose := .yes } : Act).waiver86 s86A5).established false := by
  decide +kernel

theorem symbols_need_organisation_symbol_domestic_use_and_no_privileged_purpose :
    (emblem.punishable86a s86aT).established ∧
    (({ emblem with spreadsSymbol := .no, usesSymbol := .yes } : Act).punishable86a s86aT).established ∧
    (({ emblem with spreadsSymbol := .no, inScope := .no, producesSymbolContent := .yes } : Act).punishable86a s86aT).established ∧
    (({ emblem with genuineSymbol := .no, similarSymbol := .yes } : Act).punishable86a s86aT).established ∧
    (({ emblem with genuineSymbol := .no, similarSymbol := .yes } : Act).similar86a s86aA2b).established ∧
    (emblem.genuine86a s86aA2a).established ∧
    (({ emblem with symbolOrg := .no } : Act).punishable86a s86aT).established false ∧
    (({ emblem with genuineSymbol := .no } : Act).punishable86a s86aT).established false ∧
    (({ emblem with inScope := .no } : Act).punishable86a s86aT).established false ∧
    (({ emblem with spreadsSymbol := .no } : Act).punishable86a s86aT).established false ∧
    (({ emblem with intent := .no } : Act).punishable86a s86aT).established false ∧
    (({ emblem with artOrScience := .yes } : Act).punishable86a s86aT).established false ∧
    (({ emblem with artOrScience := .yes } : Act).excluded86a s86aA3a).established ∧
    (emblem.excluded86a s86aA3a).established false ∧
    (({ emblem with lowGuilt := .yes } : Act).waiver86a s86aA3b).established ∧
    (emblem.waiver86a s86aA3b).established false ∧
    (emblem.similar86a s86aA2b).established false := by
  decide +kernel

private def demo (id description : String) (h : Act) : PackageCase :=
  ⟨"stgb-" ++ id, description, h.findings, none, [],
    ["Vorsatz, Gewalt und Zielrichtung, Planung und Bestimmtheit eines Unternehmens, Freiwilligkeit und Wirksamkeit der Reue, Rädelsführerschaft, die Eigenschaft von Partei, Vereinigung, Propagandamittel und Kennzeichen, der Zweck der Handlung, geringe Schuld und untergeordnete Mitwirkung sowie minder schwere Fälle sind festgestellt."]⟩

def cases : List PackageCase := [
  demo "80a-incite" "Der Täter fordert in einer Rede im Inland öffentlich zum Angriffskrieg auf." incite,
  demo "80a-private" "Der Täter äußert sich nur im Gespräch unter vier Augen." { incite with publicForm := .no },
  demo "80a-abroad" "Der Täter äußert sich im Ausland außerhalb des Geltungsbereichs." { incite with inScope := .no },
  demo "81-order" "Der Täter unternimmt es, mit Gewalt die verfassungsmäßige Ordnung zu stürzen." { coup with impairsFederation := .no, changesFederalOrder := .yes },
  demo "81-existence" "Der Täter unternimmt es, mit Gewalt den Bestand der Bundesrepublik zu beeinträchtigen." coup,
  demo "81-threat" "Der Täter droht mit Gewalt, um die Bundesrepublik zu beeinträchtigen." { coup with force := .no, threatForce := .yes },
  demo "81-less-severe" "Der Hochverrat ist nach Gesamtwürdigung ein minder schwerer Fall." coupLess,
  demo "81-no-force" "Der Täter setzt weder Gewalt noch Drohung mit Gewalt ein." { coup with force := .no },
  demo "81-no-aim" "Die Gewalt verfolgt weder das eine noch das andere Ziel." { coup with impairsFederation := .no },
  demo "81-no-undertaking" "Der Täter hat das Unternehmen nicht ins Werk gesetzt." { coup with undertakes := .no },
  demo "82-territory" "Der Täter unternimmt es, mit Drohung mit Gewalt ein Land einem anderen einzuverleiben." landCoup,
  demo "82-order" "Der Täter unternimmt es, mit Gewalt die Verfassungsordnung eines Landes zu ändern." { landCoup with annexesTerritory := .no, changesLandOrder := .yes, force := .yes },
  demo "82-less-severe" "Der Hochverrat gegen ein Land ist ein minder schwerer Fall." landCoupLess,
  demo "82-no-aim" "Die Tat richtet sich nur gegen den Bund, nicht gegen ein Land." coup,
  demo "83-federal" "Der Täter bereitet einen bestimmten Umsturz gegen den Bund vor." plot,
  demo "83-federal-less" "Die Vorbereitung gegen den Bund ist ein minder schwerer Fall." plotLess,
  demo "83-land" "Der Täter bereitet einen bestimmten Umsturz gegen ein Land vor." landPlot,
  demo "83-not-specific" "Das vorbereitete Unternehmen ist nicht bestimmt." { plot with specific := .no },
  demo "83-no-preparation" "Der Täter bereitet nichts vor." { plot with prepares := .no },
  demo "83a-abandon" "Der Täter gibt die Ausführung auf und wendet die erkannte Gefahr ab." regret,
  demo "83a-prevent" "Der Täter verhindert freiwillig die Vollendung der Tat." { regret with givesUp := .no, dangerAverted := .no, preventsCompletion := .yes },
  demo "83a-effort" "Die Gefahr schwindet ohne sein Zutun, er hat sich aber freiwillig und ernsthaft bemüht." { effortCase with undertakes := .yes, impairsFederation := .no, changesFederalOrder := .yes },
  demo "83a-preparation" "Der Täter gibt sein Vorhaben auf und wendet die von ihm verursachte Gefahr ab." plotRegret,
  demo "83a-involuntary" "Der Täter gibt die Tat nur unter äußerem Zwang auf." { regret with voluntary := .no },
  demo "83a-no-effort" "Die Gefahr schwindet ohne sein Zutun, ein ernsthaftes Bemühen fehlt." { effortCase with seriousEffort := .no },
  demo "83a-no-caused-danger" "Die Gefahr bei der Vorbereitung hat der Täter nicht verursacht." { plotRegret with causedDanger := .no },
  demo "84-banned" "Der Rädelsführer hält eine für verfassungswidrig erklärte Partei zusammen." chief,
  demo "84-successor" "Der Hintermann hält die Ersatzorganisation einer verbotenen Partei zusammen." { chief with partyBanned := .no, partySuccessor := .yes },
  demo "84-attempt" "Der Rädelsführer setzt zur Fortführung der verbotenen Partei an." { chief with cohesion := .no, beginsDirectly := .yes },
  demo "84-no-leader" "Der Täter ist weder Rädelsführer noch Hintermann." { chief with leader := .no },
  demo "84-no-party" "Die Partei ist nicht verboten und keine Ersatzorganisation." { chief with partyBanned := .no },
  demo "84-member" "Der Täter betätigt sich als Mitglied der verbotenen Partei." joiner,
  demo "84-support" "Der Täter unterstützt die weitere Betätigung der verbotenen Partei." { joiner with memberActive := .no, supports := .yes },
  demo "84-decision" "Der Täter handelt einer Sachentscheidung des Bundesverfassungsgerichts zuwider." defiance,
  demo "84-article-18" "Die Sachentscheidung ist im Verfahren nach Artikel 18 des Grundgesetzes ergangen." { defiance with decisionArt21 := .no, decisionArt18 := .yes },
  demo "84-measure" "Der Täter missachtet eine vollziehbare Maßnahme im Vollzug der Entscheidung." { defiance with decisionArt21 := .no, enforceableMeasure := .yes },
  demo "84-minor-participant" "Der Mitläufer hat nur geringe Schuld und eine untergeordnete Rolle." { joiner with lowGuilt := .yes, minorRole := .yes },
  demo "84-major-participant" "Der Mitläufer hat geringe Schuld, spielte aber keine untergeordnete Rolle." { joiner with lowGuilt := .yes },
  demo "84-repentance" "Das Mitglied bemüht sich freiwillig und ernsthaft, das Fortbestehen der Partei zu verhindern." reformed,
  demo "84-goal-reached" "Das Bemühen führt dazu, dass die Partei nicht fortbesteht." { reformed with goalAchieved := .yes },
  demo "84-involuntary-effort" "Das Bemühen des Mitglieds geschieht unfreiwillig." { reformed with voluntary := .no },
  demo "85-successor-party" "Der Rädelsführer hält die nach dem Parteiengesetz festgestellte Ersatzorganisation zusammen." chief85,
  demo "85-banned-association" "Der Hintermann hält eine unanfechtbar verbotene Vereinigung zusammen." { chief85 with successorGroup := .no, bannedAssoc := .yes },
  demo "85-successor-association" "Der Rädelsführer führt die Ersatzorganisation einer verbotenen Vereinigung." { chief85 with successorGroup := .no, successorAssoc := .yes },
  demo "85-attempt" "Der Rädelsführer setzt zur Fortführung der verbotenen Vereinigung an." { chief85 with cohesion := .no, beginsDirectly := .yes },
  demo "85-no-ban" "Die Vereinigung ist weder verboten noch Ersatzorganisation." { chief85 with successorGroup := .no },
  demo "85-member" "Der Täter betätigt sich als Mitglied der verbotenen Vereinigung." joiner85,
  demo "85-support" "Der Täter unterstützt die verbotene Vereinigung." { joiner85 with memberActive := .no, supports := .yes },
  demo "85-minor-participant" "Der Mitläufer der Vereinigung hat geringe Schuld und untergeordnete Bedeutung." { joiner85 with lowGuilt := .yes, minorRole := .yes },
  demo "85-repentance" "Das Mitglied bemüht sich freiwillig und ernsthaft, das Fortbestehen der Vereinigung zu verhindern." { joiner85 with voluntary := .yes, seriousEffort := .yes, endeavours := .yes },
  demo "85-goal-reached" "Das Bemühen führt dazu, dass die Vereinigung nicht fortbesteht." { joiner85 with voluntary := .yes, seriousEffort := .yes, endeavours := .yes, goalAchieved := .yes },
  demo "86-party" "Der Täter verteilt im Inland Flugblätter einer verbotenen Partei." leaflet,
  demo "86-association" "Der Täter macht Schriften einer verbotenen Vereinigung öffentlich zugänglich." { leaflet with propParty := .no, propAssoc := .yes, spreads := .no, makesAccessible := .yes },
  demo "86-foreign" "Der Täter führt Material einer ausländischen Stelle für eine verbotene Vereinigung ein." { leaflet with propParty := .no, propForeign := .yes, spreads := .no, preparesDistribution := .yes },
  demo "86-nazi" "Der Täter hält Schriften vorrätig, die nationalsozialistische Bestrebungen fortsetzen sollen." { leaflet with propParty := .no, propNazi := .yes, spreads := .no, preparesDistribution := .yes },
  demo "86-annex" "Der Täter verbreitet Propagandamittel einer in der EU-Terrorliste aufgeführten Organisation." listed,
  demo "86-science" "Der Historiker verbreitet das Propagandamittel zu Lehrzwecken." { leaflet with researchOrTeaching := .yes },
  demo "86-reporting" "Die Zeitung zeigt das Propagandamittel in einer Berichterstattung über das Zeitgeschehen." { leaflet with reporting := .yes },
  demo "86-annex-science" "Die Forscherin verbreitet das Material der aufgeführten Organisation zu Forschungszwecken." { listed with researchOrTeaching := .yes },
  demo "86-no-content" "Der Inhalt richtet sich nicht gegen die freiheitliche demokratische Grundordnung." { leaflet with contentAgainstOrder := .no },
  demo "86-no-state-content" "Der Inhalt der aufgeführten Organisation richtet sich nicht gegen Bestand oder Sicherheit eines Staates." { listed with contentAgainstState := .no },
  demo "86-no-handling" "Der Täter besitzt das Propagandamittel nur und gibt es nicht weiter." { leaflet with spreads := .no },
  demo "86-low-guilt" "Der Täter verbreitet das Propagandamittel mit geringer Schuld." { leaflet with lowGuilt := .yes },
  demo "86a-spread" "Der Täter verbreitet im Inland Fahnen einer verbotenen Organisation." emblem,
  demo "86a-use" "Der Täter zeigt öffentlich in einer Versammlung ein Kennzeichen einer verbotenen Organisation." { emblem with spreadsSymbol := .no, usesSymbol := .yes },
  demo "86a-produce" "Der Täter stellt Aufkleber mit dem Kennzeichen her, um sie zu verbreiten." { emblem with spreadsSymbol := .no, producesSymbolContent := .yes },
  demo "86a-similar" "Der Täter verbreitet ein dem Kennzeichen zum Verwechseln ähnliches Abzeichen." { emblem with genuineSymbol := .no, similarSymbol := .yes },
  demo "86a-science" "Das Museum zeigt das Kennzeichen zu wissenschaftlichen Zwecken." { emblem with artOrScience := .yes },
  demo "86a-no-organisation" "Das Zeichen gehört keiner der bezeichneten Organisationen." { emblem with symbolOrg := .no },
  demo "86a-not-symbol" "Das Zeichen ist weder Kennzeichen noch ihm zum Verwechseln ähnlich." { emblem with genuineSymbol := .no },
  demo "86a-abroad" "Der Täter verbreitet das Kennzeichen nur außerhalb des Inlands." { emblem with inScope := .no },
  demo "86a-low-guilt" "Der Täter verwendet das Kennzeichen mit geringer Schuld." { emblem with lowGuilt := .yes }
]

end Examples

def package : Package := ⟨"state-protection",
  "Friedensverrat, Hochverrat und Gefährdung des demokratischen Rechtsstaates nach §§ 80a bis 86a StGB",
  Examples.cases⟩

end GermanLegalLean.StGB.StateProtection
