import GermanLegalLean.Statutes.StGB.Package

namespace GermanLegalLean.StGB.TerritorialScope

open GermanLegalLean.BGB

/-- Aussagenkennungen der Quellenakte `stgb-territorial-scope`. -/
def inlandSource := "stgb.3.1.applies-to-domestic-acts"
def shipAircraftSource := "stgb.4.1.applies-to-german-ships-and-aircraft"
def section5Nr2Source := "stgb.5.nr2.high-treason"
def section5Nr3Source := "stgb.5.nr3.endangering-democratic-rule-of-law"
def section5Nr4Source := "stgb.5.nr4.treason-and-endangering-external-security"
def section5Nr5Source := "stgb.5.nr5.offences-against-national-defence"
def section5Nr5aSource := "stgb.5.nr5a.resistance-to-state-authority-and-public-order"
def section5Nr6Source := "stgb.5.nr6.offences-against-personal-freedom"
def section5Nr7Source := "stgb.5.nr7.breach-of-business-secrets"
def section5Nr8Source := "stgb.5.nr8.sexual-self-determination"
def section5Nr9Source := "stgb.5.nr9.offences-against-life"
def section5Nr9aSource := "stgb.5.nr9a.bodily-integrity"
def section5Nr10Source := "stgb.5.nr10.false-testimony-perjury"
def section5Nr10aSource := "stgb.5.nr10a.sports-betting-fraud-manipulation"
def section5Nr11Source := "stgb.5.nr11.environmental-offences-exclusive-economic-zone"
def section5Nr11aSource := "stgb.5.nr11a.section328-offences"
def section5Nr12Source := "stgb.5.nr12.german-official-abroad"
def section5Nr13Source := "stgb.5.nr13.foreign-official"
def section5Nr14Source := "stgb.5.nr14.offences-against-officials-and-soldiers"
def section5Nr15Source := "stgb.5.nr15.offences-in-office"
def section5Nr16Source := "stgb.5.nr16.bribery-of-mandate-holders"
def section5Nr17Source := "stgb.5.nr17.organ-and-tissue-trafficking"
def section6Nr2Source := "stgb.6.nr2.nuclear-explosives-radiation-offences"
def section6Nr3Source := "stgb.6.nr3.attacks-on-air-and-sea-transport"
def section6Nr4Source := "stgb.6.nr4.human-trafficking"
def section6Nr5Source := "stgb.6.nr5.unauthorised-distribution-of-narcotics"
def section6Nr6Source := "stgb.6.nr6.dissemination-of-pornographic-content"
def section6Nr7Source := "stgb.6.nr7.counterfeiting-money-securities-payment-cards"
def section6Nr8Source := "stgb.6.nr8.subsidy-fraud"
def section6Nr9Source := "stgb.6.nr9.offences-under-binding-interstate-agreements"
def section7Abs1Source := "stgb.7.1.applies-to-acts-abroad-against-germans"
def section7Abs2Source := "stgb.7.2.other-acts-abroad-introduction"
def section7Abs2Nr1Source := "stgb.7.2.nr1.offender-german-at-or-after-act"
def section7Abs2Nr2Source := "stgb.7.2.nr2.foreigner-in-inland-extradition-blocked"
def timeOfOffenceSource := "stgb.8.1.time-of-offence-by-action-or-omission"
def resultTimeSource := "stgb.8.2.result-time-not-determinative"
def locusSource := "stgb.9.1.locus-of-offence-action-and-result"
def participationLocusSource := "stgb.9.2.participation-locus"
def participationInlandSource := "stgb.9.2s2.participation-by-inland-action-applies"

structure Facts where
  actSubject : String := "Tat T"
  actionAt : Tick := 10
  omissionDutyAt : Tick := 10
  resultAt : Tick := 10
  asOf : Tick := 20
  /-- Handlungsort im Inland (Begehungsort im Sinne des § 9 Abs. 1). -/
  actionInInland : Evidence := .unknown
  /-- Erfolgsort im Inland (Begehungsort im Sinne des § 9 Abs. 1). -/
  resultInInland : Evidence := .unknown
  /-- Ein bestimmter Handlungsort ist festgestellt (§ 9 Abs. 1, erste Alternative). -/
  actionPlaceEstablished : Evidence := .unknown
  /-- Der zum Tatbestand gehörende Erfolg ist an einem bestimmten Ort eingetreten. -/
  resultOccurredAtPlace : Evidence := .unknown
  /-- Der Erfolg sollte nach der Vorstellung des Täters an einem bestimmten Ort eintreten. -/
  resultIntendedAtPlace : Evidence := .unknown
  /-- Die Teilnahme ist an dem Ort begangen, an dem die Haupttat begangen ist. -/
  participationAtMainActPlace : Evidence := .unknown
  /-- Der Teilnehmer hat an einem bestimmten Ort gehandelt oder handeln müssen. -/
  participantActedAtPlace : Evidence := .unknown
  /-- Nach der Vorstellung des Teilnehmers sollte die Tat an einem bestimmten Ort begangen werden. -/
  participantIntendedMainActPlace : Evidence := .unknown
  /-- Der Teilnehmer hat an einer Auslandstat im Inland gehandelt (§ 9 Abs. 2 Satz 2). -/
  participantActedInland : Evidence := .unknown
  actOnShip : Evidence := .unknown
  /-- Das Schiff ist berechtigt, die Bundesflagge zu führen (§ 4). -/
  shipEntitledGermanFlag : Evidence := .unknown
  actInAircraft : Evidence := .unknown
  /-- Das Luftfahrzeug ist berechtigt, das Staatszugehörigkeitszeichen der Bundesrepublik Deutschland zu führen (§ 4). -/
  aircraftEntitledGermanMark : Evidence := .unknown
  /-- Die Tat wurde im Ausland begangen (gemeinsame Prämisse der §§ 5 bis 7 und 9 Abs. 2 Satz 2). -/
  actAbroad : Evidence := .unknown
  s5Nr2Hochverrat : Evidence := .unknown
  s5Nr3DemokratischerRechtsstaat : Evidence := .unknown
  s5Nr4Landesverrat : Evidence := .unknown
  s5Nr5Landesverteidigung : Evidence := .unknown
  s5Nr5aWiderstandOeffentlicheOrdnung : Evidence := .unknown
  s5Nr6PersoenlicheFreiheit : Evidence := .unknown
  s5Nr7BetriebsGeheimnis : Evidence := .unknown
  s5Nr8SexuelleSelbstbestimmung : Evidence := .unknown
  s5Nr9Leben : Evidence := .unknown
  s5Nr9aKoerperlicheUnversehrtheit : Evidence := .unknown
  s5Nr10FalscheAussageMeineid : Evidence := .unknown
  s5Nr10aSportwettbetrug : Evidence := .unknown
  s5Nr11UmweltAWZ : Evidence := .unknown
  s5Nr11a328 : Evidence := .unknown
  s5Nr12DeutscherAmtstraeger : Evidence := .unknown
  s5Nr13AuslaendischerAmtstraeger : Evidence := .unknown
  s5Nr14GegenAmtstraeger : Evidence := .unknown
  s5Nr15StraftatenImAmt : Evidence := .unknown
  s5Nr16Mandatstraeger : Evidence := .unknown
  s5Nr17OrganGewebehandel : Evidence := .unknown
  s6Nr2KernenergieSprengstoffStrahlung : Evidence := .unknown
  s6Nr3LuftSeeverkehr : Evidence := .unknown
  s6Nr4Menschenhandel : Evidence := .unknown
  s6Nr5BetaeubungsmittelVertrieb : Evidence := .unknown
  s6Nr6PornographischeInhalte : Evidence := .unknown
  s6Nr7Faelschung : Evidence := .unknown
  s6Nr8Subventionsbetrug : Evidence := .unknown
  s6Nr9Abkommen : Evidence := .unknown
  /-- Die Auslandstat wurde gegen einen Deutschen begangen (§ 7 Abs. 1). -/
  actAgainstGerman : Evidence := .unknown
  /-- Die Tat ist am Tatort mit Strafe bedroht (§ 7 Abs. 1 und Abs. 2). -/
  punishableAtLocus : Evidence := .unknown
  /-- Der Tatort unterliegt keiner Strafgewalt (§ 7 Abs. 1 und Abs. 2). -/
  locusNoCriminalJurisdiction : Evidence := .unknown
  /-- Der Täter war zur Zeit der Tat Deutscher oder ist es nach der Tat geworden (§ 7 Abs. 2 Nr. 1). -/
  offenderGermanAtOrAfterAct : Evidence := .unknown
  /-- Der Täter war zur Zeit der Tat Ausländer, ist im Inland betroffen und wird trotz zulässiger Auslieferung nicht ausgeliefert (§ 7 Abs. 2 Nr. 2). -/
  offenderForeignExtraditionBlocked : Evidence := .unknown
  /-- Der Täter oder Teilnehmer hat zur festgestellten Handlungszeit gehandelt (§ 8). -/
  actorOrParticipantActed : Evidence := .unknown
  /-- Im Falle des Unterlassens hätte der Täter oder Teilnehmer zur festgestellten Zeit handeln müssen (§ 8). -/
  omissionDutyAtTime : Evidence := .unknown
  /-- Der Zeitpunkt des Eintritts des Erfolgseintritts ist festgestellt (§ 8 Satz 2). -/
  resultTimeEstablished : Evidence := .unknown
  deriving Repr

inductive Outcome where
  | germanLawAppliesInland
  | germanLawAppliesShipOrAircraft
  | germanLawAppliesSpecialInlandRelation
  | germanLawAppliesUniversalJurisdiction
  | germanLawAppliesAbroadAgainstGerman
  | germanLawAppliesAbroadByGermanOffender
  | germanLawAppliesAbroadExtraditionBlocked
  | germanLawAppliesParticipationInlandAction
  | timeOfOffenceByActionOrOmission
  | resultTimeNotDeterminative
  | locusOfOffenceDetermined
  | participationLocusDetermined
  deriving Repr

def Outcome.text : Outcome → String
  | .germanLawAppliesInland =>
      "Das deutsche Strafrecht gilt für die im Inland begangene Tat (§ 3)."
  | .germanLawAppliesShipOrAircraft =>
      "Das deutsche Strafrecht gilt für die Tat auf dem zur Bundesflagge oder zum Staatszugehörigkeitszeichen berechtigten Schiff oder Luftfahrzeug (§ 4)."
  | .germanLawAppliesSpecialInlandRelation =>
      "Das deutsche Strafrecht gilt, unabhängig vom Recht des Tatorts, für diese Auslandstat mit besonderem Inlandsbezug (§ 5)."
  | .germanLawAppliesUniversalJurisdiction =>
      "Das deutsche Strafrecht gilt weiter, unabhängig vom Recht des Tatorts, für diese im Ausland begangene Tat gegen ein international geschütztes Rechtsgut (§ 6)."
  | .germanLawAppliesAbroadAgainstGerman =>
      "Das deutsche Strafrecht gilt für die im Ausland gegen einen Deutschen begangene Tat (§ 7 Abs. 1)."
  | .germanLawAppliesAbroadByGermanOffender =>
      "Das deutsche Strafrecht gilt für die andere im Ausland begangene Tat (§ 7 Abs. 2 Nr. 1)."
  | .germanLawAppliesAbroadExtraditionBlocked =>
      "Das deutsche Strafrecht gilt für die andere im Ausland begangene Tat (§ 7 Abs. 2 Nr. 2)."
  | .germanLawAppliesParticipationInlandAction =>
      "Für die Teilnahme gilt das deutsche Strafrecht, auch wenn die Auslandstat nach dem Recht des Tatorts nicht mit Strafe bedroht ist (§ 9 Abs. 2 Satz 2)."
  | .timeOfOffenceByActionOrOmission =>
      "Die Tat ist zu der Zeit begangen, zu welcher der Täter oder der Teilnehmer gehandelt hat oder im Falle des Unterlassens hätte handeln müssen (§ 8 Satz 1)."
  | .resultTimeNotDeterminative =>
      "Wann der Erfolg eintritt, ist für die Zeit der Tat nicht maßgebend (§ 8 Satz 2)."
  | .locusOfOffenceDetermined =>
      "Die Tat ist an diesem Ort begangen (§ 9 Abs. 1)."
  | .participationLocusDetermined =>
      "Die Teilnahme ist an diesem Ort begangen (§ 9 Abs. 2 Satz 1)."

def inlandByActionRule (facts : Facts) : Branch Outcome :=
  ⟨"inland-by-action", [inlandSource], facts.actSubject, .germanLawAppliesInland,
    .all [observedTime "Begehung der Tat" facts.actionAt facts.asOf,
      .fact "Der Täter hat im Inland gehandelt oder im Falle des Unterlassens im Inland handeln müssen"
        facts.actionInInland [inlandSource]], some facts.actionAt⟩

def inlandByResultRule (facts : Facts) : Branch Outcome :=
  ⟨"inland-by-result", [inlandSource], facts.actSubject, .germanLawAppliesInland,
    .all [observedTime "Eintritt des Erfolgs" facts.resultAt facts.asOf,
      .fact "Der zum Tatbestand gehörende Erfolg ist im Inland eingetreten oder sollte nach der Vorstellung des Täters im Inland eintreten"
        facts.resultInInland [inlandSource]], some facts.resultAt⟩

def shipRule (facts : Facts) : Branch Outcome :=
  ⟨"ship-german-flag", [shipAircraftSource], facts.actSubject, .germanLawAppliesShipOrAircraft,
    .all [observedTime "Begehung der Tat" facts.actionAt facts.asOf,
      .fact "Die Tat wurde auf einem Schiff begangen" facts.actOnShip [shipAircraftSource],
      .fact "Das Schiff ist berechtigt, die Bundesflagge zu führen"
        facts.shipEntitledGermanFlag [shipAircraftSource]], some facts.actionAt⟩

def aircraftRule (facts : Facts) : Branch Outcome :=
  ⟨"aircraft-german-mark", [shipAircraftSource], facts.actSubject, .germanLawAppliesShipOrAircraft,
    .all [observedTime "Begehung der Tat" facts.actionAt facts.asOf,
      .fact "Die Tat wurde in einem Luftfahrzeug begangen" facts.actInAircraft [shipAircraftSource],
      .fact "Das Luftfahrzeug ist berechtigt, das Staatszugehörigkeitszeichen der Bundesrepublik Deutschland zu führen"
        facts.aircraftEntitledGermanMark [shipAircraftSource]], some facts.actionAt⟩

/-- Katalogregel der §§ 5 und 6: Die Katalogzugehörigkeit einschließlich aller in der
    Nummer genannten Untervoraussetzungen ist eine eigene Fallfeststellung. -/
def catalogRule (id label source : String) (flag : Evidence) (outcome : Outcome) (facts : Facts) : Branch Outcome :=
  ⟨id, [source], facts.actSubject, outcome,
    .all [.fact "Die Tat wurde im Ausland begangen" facts.actAbroad [source],
      .fact label flag [source]], some facts.actionAt⟩

def section5Nr2Rule (facts : Facts) : Branch Outcome :=
  catalogRule "s5-nr2" "Die Tat fällt unter Nummer 2 (Hochverrat, §§ 81 bis 83)" section5Nr2Source facts.s5Nr2Hochverrat .germanLawAppliesSpecialInlandRelation facts

def section5Nr3Rule (facts : Facts) : Branch Outcome :=
  catalogRule "s5-nr3" "Die Tat fällt unter Nummer 3 (Gefährdung des demokratischen Rechtsstaates) einschließlich der Voraussetzungen der Buchstaben a bis e" section5Nr3Source facts.s5Nr3DemokratischerRechtsstaat .germanLawAppliesSpecialInlandRelation facts

def section5Nr4Rule (facts : Facts) : Branch Outcome :=
  catalogRule "s5-nr4" "Die Tat fällt unter Nummer 4 (Landesverrat und Gefährdung der äußeren Sicherheit, §§ 94 bis 100a)" section5Nr4Source facts.s5Nr4Landesverrat .germanLawAppliesSpecialInlandRelation facts

def section5Nr5Rule (facts : Facts) : Branch Outcome :=
  catalogRule "s5-nr5" "Die Tat fällt unter Nummer 5 (Straftaten gegen die Landesverteidigung) einschließlich der Voraussetzungen der Buchstaben a und b" section5Nr5Source facts.s5Nr5Landesverteidigung .germanLawAppliesSpecialInlandRelation facts

def section5Nr5aRule (facts : Facts) : Branch Outcome :=
  catalogRule "s5-nr5a" "Die Tat fällt unter Nummer 5a (Widerstand gegen die Staatsgewalt und Straftaten gegen die öffentliche Ordnung) einschließlich der Voraussetzungen der Buchstaben a bis c" section5Nr5aSource facts.s5Nr5aWiderstandOeffentlicheOrdnung .germanLawAppliesSpecialInlandRelation facts

def section5Nr6Rule (facts : Facts) : Branch Outcome :=
  catalogRule "s5-nr6" "Die Tat fällt unter Nummer 6 (Straftaten gegen die persönliche Freiheit) einschließlich der Voraussetzungen der Buchstaben a bis c" section5Nr6Source facts.s5Nr6PersoenlicheFreiheit .germanLawAppliesSpecialInlandRelation facts

def section5Nr7Rule (facts : Facts) : Branch Outcome :=
  catalogRule "s5-nr7" "Die Tat fällt unter Nummer 7 (Verletzung von Betriebs- oder Geschäftsgeheimnissen mit dem dort bezeichneten Inlandsbezug)" section5Nr7Source facts.s5Nr7BetriebsGeheimnis .germanLawAppliesSpecialInlandRelation facts

def section5Nr8Rule (facts : Facts) : Branch Outcome :=
  catalogRule "s5-nr8" "Die Tat fällt unter Nummer 8 (Straftaten gegen die sexuelle Selbstbestimmung) und der Täter ist zur Zeit der Tat Deutscher oder hat seine Lebensgrundlage im Inland" section5Nr8Source facts.s5Nr8SexuelleSelbstbestimmung .germanLawAppliesSpecialInlandRelation facts

def section5Nr9Rule (facts : Facts) : Branch Outcome :=
  catalogRule "s5-nr9" "Die Tat fällt unter Nummer 9 (Straftaten gegen das Leben) einschließlich der Voraussetzungen der Buchstaben a und b" section5Nr9Source facts.s5Nr9Leben .germanLawAppliesSpecialInlandRelation facts

def section5Nr9aRule (facts : Facts) : Branch Outcome :=
  catalogRule "s5-nr9a" "Die Tat fällt unter Nummer 9a (Straftaten gegen die körperliche Unversehrtheit) einschließlich der Voraussetzungen der Buchstaben a und b" section5Nr9aSource facts.s5Nr9aKoerperlicheUnversehrtheit .germanLawAppliesSpecialInlandRelation facts

def section5Nr10Rule (facts : Facts) : Branch Outcome :=
  catalogRule "s5-nr10" "Die Tat fällt unter Nummer 10 (falsche uneidliche Aussage, Meineid und falsche Versicherung an Eides Statt in einem dort bezeichneten Verfahren)" section5Nr10Source facts.s5Nr10FalscheAussageMeineid .germanLawAppliesSpecialInlandRelation facts

def section5Nr10aRule (facts : Facts) : Branch Outcome :=
  catalogRule "s5-nr10a" "Die Tat fällt unter Nummer 10a (Sportwettbetrug und Manipulation von berufssportlichen Wettbewerben mit Bezug zu einem im Inland stattfindenden Wettbewerb)" section5Nr10aSource facts.s5Nr10aSportwettbetrug .germanLawAppliesSpecialInlandRelation facts

def section5Nr11Rule (facts : Facts) : Branch Outcome :=
  catalogRule "s5-nr11" "Die Tat fällt unter Nummer 11 (Straftaten gegen die Umwelt in der deutschen ausschließlichen Wirtschaftszone, soweit anzuwendende Übereinkommen ihre Verfolgung gestatten)" section5Nr11Source facts.s5Nr11UmweltAWZ .germanLawAppliesSpecialInlandRelation facts

def section5Nr11aRule (facts : Facts) : Branch Outcome :=
  catalogRule "s5-nr11a" "Die Tat fällt unter Nummer 11a (Straftaten nach § 328 Abs. 2 Nr. 3 und 4, Abs. 4 und 5, auch in Verbindung mit § 330, durch einen zur Zeit der Tat Deutschen)" section5Nr11aSource facts.s5Nr11a328 .germanLawAppliesSpecialInlandRelation facts

def section5Nr12Rule (facts : Facts) : Branch Outcome :=
  catalogRule "s5-nr12" "Die Tat fällt unter Nummer 12 (deutscher Amtsträger oder für den öffentlichen Dienst besonders Verpflichteter im dienstlichen Aufenthalt oder in Beziehung auf den Dienst)" section5Nr12Source facts.s5Nr12DeutscherAmtstraeger .germanLawAppliesSpecialInlandRelation facts

def section5Nr13Rule (facts : Facts) : Branch Outcome :=
  catalogRule "s5-nr13" "Die Tat fällt unter Nummer 13 (Ausländer als Amtsträger oder für den öffentlichen Dienst besonders Verpflichteter)" section5Nr13Source facts.s5Nr13AuslaendischerAmtstraeger .germanLawAppliesSpecialInlandRelation facts

def section5Nr14Rule (facts : Facts) : Branch Outcome :=
  catalogRule "s5-nr14" "Die Tat fällt unter Nummer 14 (Tat gegen einen Amtsträger, einen für den öffentlichen Dienst besonders Verpflichteten oder einen Soldaten der Bundeswehr in der dort bezeichneten Dienstbeziehung)" section5Nr14Source facts.s5Nr14GegenAmtstraeger .germanLawAppliesSpecialInlandRelation facts

def section5Nr15Rule (facts : Facts) : Branch Outcome :=
  catalogRule "s5-nr15" "Die Tat fällt unter Nummer 15 (Straftaten im Amt, §§ 331 bis 337) einschließlich einer der Voraussetzungen der Buchstaben a bis d" section5Nr15Source facts.s5Nr15StraftatenImAmt .germanLawAppliesSpecialInlandRelation facts

def section5Nr16Rule (facts : Facts) : Branch Outcome :=
  catalogRule "s5-nr16" "Die Tat fällt unter Nummer 16 (Bestechlichkeit und Bestechung von Mandatsträgern, § 108e, und unzulässige Interessenwahrnehmung, § 108f) einschließlich einer der Voraussetzungen der Buchstaben a und b" section5Nr16Source facts.s5Nr16Mandatstraeger .germanLawAppliesSpecialInlandRelation facts

def section5Nr17Rule (facts : Facts) : Branch Outcome :=
  catalogRule "s5-nr17" "Die Tat fällt unter Nummer 17 (Organ- und Gewebehandel, § 18 des Transplantationsgesetzes) durch einen zur Zeit der Tat Deutschen" section5Nr17Source facts.s5Nr17OrganGewebehandel .germanLawAppliesSpecialInlandRelation facts

def section6Nr2Rule (facts : Facts) : Branch Outcome :=
  catalogRule "s6-nr2" "Die Tat fällt unter Nummer 2 (Kernenergie-, Sprengstoff- und Strahlungsverbrechen in den dort bezeichneten Fällen)" section6Nr2Source facts.s6Nr2KernenergieSprengstoffStrahlung .germanLawAppliesUniversalJurisdiction facts

def section6Nr3Rule (facts : Facts) : Branch Outcome :=
  catalogRule "s6-nr3" "Die Tat fällt unter Nummer 3 (Angriffe auf den Luft- und Seeverkehr, § 316c)" section6Nr3Source facts.s6Nr3LuftSeeverkehr .germanLawAppliesUniversalJurisdiction facts

def section6Nr4Rule (facts : Facts) : Branch Outcome :=
  catalogRule "s6-nr4" "Die Tat fällt unter Nummer 4 (Menschenhandel, § 232)" section6Nr4Source facts.s6Nr4Menschenhandel .germanLawAppliesUniversalJurisdiction facts

def section6Nr5Rule (facts : Facts) : Branch Outcome :=
  catalogRule "s6-nr5" "Die Tat fällt unter Nummer 5 (unbefugter Vertrieb von Betäubungsmitteln)" section6Nr5Source facts.s6Nr5BetaeubungsmittelVertrieb .germanLawAppliesUniversalJurisdiction facts

def section6Nr6Rule (facts : Facts) : Branch Outcome :=
  catalogRule "s6-nr6" "Die Tat fällt unter Nummer 6 (Verbreitung pornographischer Inhalte in den dort bezeichneten Fällen)" section6Nr6Source facts.s6Nr6PornographischeInhalte .germanLawAppliesUniversalJurisdiction facts

def section6Nr7Rule (facts : Facts) : Branch Outcome :=
  catalogRule "s6-nr7" "Die Tat fällt unter Nummer 7 (Geld- und Wertpapierfälschung, Fälschung von Zahlungskarten mit Garantiefunktion sowie deren Vorbereitung in den dort bezeichneten Fällen)" section6Nr7Source facts.s6Nr7Faelschung .germanLawAppliesUniversalJurisdiction facts

def section6Nr8Rule (facts : Facts) : Branch Outcome :=
  catalogRule "s6-nr8" "Die Tat fällt unter Nummer 8 (Subventionsbetrug, § 264)" section6Nr8Source facts.s6Nr8Subventionsbetrug .germanLawAppliesUniversalJurisdiction facts

def section6Nr9Rule (facts : Facts) : Branch Outcome :=
  catalogRule "s6-nr9" "Die Tat fällt unter Nummer 9 (nach einem für die Bundesrepublik Deutschland verbindlichen zwischenstaatlichen Abkommen auch im Ausland zu verfolgen)" section6Nr9Source facts.s6Nr9Abkommen .germanLawAppliesUniversalJurisdiction facts

/-- Die Tatortrechtsbedingung des § 7 Abs. 1 und Abs. 2 als Alternative. -/
def locusPunishableGuard (facts : Facts) (sources : List String) : Guard :=
  .any [.fact "Die Tat ist am Tatort mit Strafe bedroht" facts.punishableAtLocus sources,
    .fact "Der Tatort unterliegt keiner Strafgewalt" facts.locusNoCriminalJurisdiction sources]

def abroadAgainstGermanRule (facts : Facts) : Branch Outcome :=
  ⟨"abroad-against-german", [section7Abs1Source], facts.actSubject, .germanLawAppliesAbroadAgainstGerman,
    .all [observedTime "Begehung der Tat" facts.actionAt facts.asOf,
      .fact "Die Tat wurde im Ausland gegen einen Deutschen begangen" facts.actAbroad [section7Abs1Source],
      .fact "Die Tat wurde gegen einen Deutschen begangen" facts.actAgainstGerman [section7Abs1Source],
      locusPunishableGuard facts [section7Abs1Source]], some facts.actionAt⟩

def abroadByGermanOffenderRule (facts : Facts) : Branch Outcome :=
  ⟨"abroad-offender-german", [section7Abs2Source, section7Abs2Nr1Source], facts.actSubject, .germanLawAppliesAbroadByGermanOffender,
    .all [observedTime "Begehung der Tat" facts.actionAt facts.asOf,
      .fact "Die Tat wurde im Ausland begangen" facts.actAbroad [section7Abs2Source],
      locusPunishableGuard facts [section7Abs2Source],
      .fact "Der Täter war zur Zeit der Tat Deutscher oder ist es nach der Tat geworden"
        facts.offenderGermanAtOrAfterAct [section7Abs2Nr1Source]], some facts.actionAt⟩

def abroadExtraditionBlockedRule (facts : Facts) : Branch Outcome :=
  ⟨"abroad-offender-extradition-blocked", [section7Abs2Source, section7Abs2Nr2Source], facts.actSubject, .germanLawAppliesAbroadExtraditionBlocked,
    .all [observedTime "Begehung der Tat" facts.actionAt facts.asOf,
      .fact "Die Tat wurde im Ausland begangen" facts.actAbroad [section7Abs2Source],
      locusPunishableGuard facts [section7Abs2Source],
      .fact "Der Täter war zur Zeit der Tat Ausländer, ist im Inland betroffen und wird, obwohl das Auslieferungsgesetz seine Auslieferung nach der Art der Tat zuließe, nicht ausgeliefert, weil ein Auslieferungsersuchen innerhalb angemessener Frist nicht gestellt oder abgelehnt wird oder die Auslieferung nicht ausführbar ist"
        facts.offenderForeignExtraditionBlocked [section7Abs2Nr2Source]], some facts.actionAt⟩

def timeByActionRule (facts : Facts) : Branch Outcome :=
  ⟨"time-by-action", [timeOfOffenceSource], facts.actSubject, .timeOfOffenceByActionOrOmission,
    .all [observedTime "Handlung des Täters oder Teilnehmers" facts.actionAt facts.asOf,
      .fact "Der Täter oder Teilnehmer hat zu dieser Zeit gehandelt"
        facts.actorOrParticipantActed [timeOfOffenceSource]], some facts.actionAt⟩

def timeByOmissionRule (facts : Facts) : Branch Outcome :=
  ⟨"time-by-omission", [timeOfOffenceSource], facts.actSubject, .timeOfOffenceByActionOrOmission,
    .all [observedTime "Zeit, zu der im Falle des Unterlassens gehandelt werden musste" facts.omissionDutyAt facts.asOf,
      .fact "Der Täter oder Teilnehmer hätte im Falle des Unterlassens zu dieser Zeit handeln müssen"
        facts.omissionDutyAtTime [timeOfOffenceSource]], some facts.omissionDutyAt⟩

def resultTimeRule (facts : Facts) : Branch Outcome :=
  ⟨"result-time-not-determinative", [resultTimeSource], facts.actSubject, .resultTimeNotDeterminative,
    .all [observedTime "Eintritt des Erfolgs" facts.resultAt facts.asOf,
      .fact "Der Zeitpunkt des Eintritts des Erfolgs ist festgestellt"
        facts.resultTimeEstablished [resultTimeSource]], some facts.resultAt⟩

def locusByActionRule (facts : Facts) : Branch Outcome :=
  ⟨"locus-by-action", [locusSource], facts.actSubject, .locusOfOffenceDetermined,
    .all [observedTime "Begehung der Tat" facts.actionAt facts.asOf,
      .fact "Feststeht ein Ort, an dem der Täter gehandelt hat oder im Falle des Unterlassens hätte handeln müssen"
        facts.actionPlaceEstablished [locusSource]], some facts.actionAt⟩

def locusByResultRule (facts : Facts) : Branch Outcome :=
  ⟨"locus-by-result", [locusSource], facts.actSubject, .locusOfOffenceDetermined,
    .all [observedTime "Eintritt des Erfolgs" facts.resultAt facts.asOf,
      .any [.fact "Der zum Tatbestand gehörende Erfolg ist an einem feststehenden Ort eingetreten"
          facts.resultOccurredAtPlace [locusSource],
        .fact "Der zum Tatbestand gehörende Erfolg sollte nach der Vorstellung des Täters an einem feststehenden Ort eintreten"
          facts.resultIntendedAtPlace [locusSource]]], some facts.resultAt⟩

def participationLocusRule (facts : Facts) : Branch Outcome :=
  ⟨"participation-locus", [participationLocusSource], facts.actSubject, .participationLocusDetermined,
    .all [observedTime "Begehung der Teilnahme" facts.actionAt facts.asOf,
      .any [.fact "Die Teilnahme ist an dem Ort begangen, an dem die Tat begangen ist"
          facts.participationAtMainActPlace [participationLocusSource],
        .fact "Der Teilnehmer hat an einem feststehenden Ort gehandelt oder im Falle des Unterlassens handeln müssen"
          facts.participantActedAtPlace [participationLocusSource],
        .fact "Die Tat sollte nach der Vorstellung des Teilnehmers an einem feststehenden Ort begangen werden"
          facts.participantIntendedMainActPlace [participationLocusSource]]], some facts.actionAt⟩

def participationInlandRule (facts : Facts) : Branch Outcome :=
  ⟨"participation-inland-applies", [participationInlandSource], facts.actSubject, .germanLawAppliesParticipationInlandAction,
    .all [observedTime "Begehung der Teilnahme" facts.actionAt facts.asOf,
      .fact "Die Haupttat wurde im Ausland begangen" facts.actAbroad [participationInlandSource],
      .fact "Der Teilnehmer hat an einer Auslandstat im Inland gehandelt oder im Falle des Unterlassens im Inland handeln müssen"
        facts.participantActedInland [participationInlandSource]], some facts.actionAt⟩

def branches (facts : Facts) : List (Branch Outcome) := [
  inlandByActionRule facts, inlandByResultRule facts, shipRule facts, aircraftRule facts,
  section5Nr2Rule facts, section5Nr3Rule facts, section5Nr4Rule facts, section5Nr5Rule facts, section5Nr5aRule facts,
  section5Nr6Rule facts, section5Nr7Rule facts, section5Nr8Rule facts, section5Nr9Rule facts, section5Nr9aRule facts,
  section5Nr10Rule facts, section5Nr10aRule facts, section5Nr11Rule facts, section5Nr11aRule facts,
  section5Nr12Rule facts, section5Nr13Rule facts, section5Nr14Rule facts, section5Nr15Rule facts, section5Nr16Rule facts,
  section5Nr17Rule facts, section6Nr2Rule facts, section6Nr3Rule facts, section6Nr4Rule facts, section6Nr5Rule facts,
  section6Nr6Rule facts, section6Nr7Rule facts, section6Nr8Rule facts, section6Nr9Rule facts,
  abroadAgainstGermanRule facts, abroadByGermanOffenderRule facts, abroadExtraditionBlockedRule facts,
  timeByActionRule facts, timeByOmissionRule facts, resultTimeRule facts,
  locusByActionRule facts, locusByResultRule facts, participationLocusRule facts, participationInlandRule facts ]

/-- Ohne Deutschenbezug der Auslandstat scheitert § 7 Abs. 1. -/
theorem victimNotGerman_blocksSection7Abs1 (facts : Facts)
    (victimNotGerman : facts.actAgainstGerman = .no) :
    (abroadAgainstGermanRule facts).supported = false := by
  simp [abroadAgainstGermanRule, locusPunishableGuard, Branch.supported, Guard.all, Guard.any,
    Guard.established, Guard.fact, Guard.check, observedTime, victimNotGerman]

private def base : Facts := {
  actionInInland := .no
  resultInInland := .no
  actionPlaceEstablished := .no
  resultOccurredAtPlace := .no
  resultIntendedAtPlace := .no
  participationAtMainActPlace := .no
  participantActedAtPlace := .no
  participantIntendedMainActPlace := .no
  participantActedInland := .no
  actOnShip := .no
  shipEntitledGermanFlag := .no
  actInAircraft := .no
  aircraftEntitledGermanMark := .no
  actAbroad := .no
  s5Nr2Hochverrat := .no
  s5Nr3DemokratischerRechtsstaat := .no
  s5Nr4Landesverrat := .no
  s5Nr5Landesverteidigung := .no
  s5Nr5aWiderstandOeffentlicheOrdnung := .no
  s5Nr6PersoenlicheFreiheit := .no
  s5Nr7BetriebsGeheimnis := .no
  s5Nr8SexuelleSelbstbestimmung := .no
  s5Nr9Leben := .no
  s5Nr9aKoerperlicheUnversehrtheit := .no
  s5Nr10FalscheAussageMeineid := .no
  s5Nr10aSportwettbetrug := .no
  s5Nr11UmweltAWZ := .no
  s5Nr11a328 := .no
  s5Nr12DeutscherAmtstraeger := .no
  s5Nr13AuslaendischerAmtstraeger := .no
  s5Nr14GegenAmtstraeger := .no
  s5Nr15StraftatenImAmt := .no
  s5Nr16Mandatstraeger := .no
  s5Nr17OrganGewebehandel := .no
  s6Nr2KernenergieSprengstoffStrahlung := .no
  s6Nr3LuftSeeverkehr := .no
  s6Nr4Menschenhandel := .no
  s6Nr5BetaeubungsmittelVertrieb := .no
  s6Nr6PornographischeInhalte := .no
  s6Nr7Faelschung := .no
  s6Nr8Subventionsbetrug := .no
  s6Nr9Abkommen := .no
  actAgainstGerman := .no
  punishableAtLocus := .no
  locusNoCriminalJurisdiction := .no
  offenderGermanAtOrAfterAct := .no
  offenderForeignExtraditionBlocked := .no
  actorOrParticipantActed := .no
  omissionDutyAtTime := .no
  resultTimeEstablished := .no }

private def openBranch (branch : Branch Outcome) : Bool :=
  !branch.supported && !branch.guard.established false

theorem inlandAndShipCases :
    (inlandByActionRule { base with actionInInland := .yes }).supported = true ∧
    (inlandByResultRule { base with resultInInland := .yes }).supported = true ∧
    (inlandByActionRule { base with actionInInland := .no }).supported = false ∧
    openBranch (inlandByActionRule { base with actionInInland := .unknown }) = true ∧
    (shipRule { base with actOnShip := .yes, shipEntitledGermanFlag := .yes }).supported = true ∧
    (shipRule { base with actOnShip := .yes, shipEntitledGermanFlag := .no }).supported = false ∧
    (aircraftRule { base with actInAircraft := .yes, aircraftEntitledGermanMark := .yes }).supported = true ∧
    openBranch (aircraftRule { base with actInAircraft := .yes, aircraftEntitledGermanMark := .unknown }) = true := by
  decide

theorem catalogAndAbroadCases :
    (section5Nr2Rule { base with actAbroad := .yes, s5Nr2Hochverrat := .yes }).supported = true ∧
    (section5Nr3Rule { base with actAbroad := .yes, s5Nr3DemokratischerRechtsstaat := .yes }).supported = true ∧
    (section5Nr4Rule { base with actAbroad := .yes, s5Nr4Landesverrat := .yes }).supported = true ∧
    (section5Nr5Rule { base with actAbroad := .yes, s5Nr5Landesverteidigung := .yes }).supported = true ∧
    (section5Nr5aRule { base with actAbroad := .yes, s5Nr5aWiderstandOeffentlicheOrdnung := .yes }).supported = true ∧
    (section5Nr6Rule { base with actAbroad := .yes, s5Nr6PersoenlicheFreiheit := .yes }).supported = true ∧
    (section5Nr7Rule { base with actAbroad := .yes, s5Nr7BetriebsGeheimnis := .yes }).supported = true ∧
    (section5Nr8Rule { base with actAbroad := .yes, s5Nr8SexuelleSelbstbestimmung := .yes }).supported = true ∧
    (section5Nr9Rule { base with actAbroad := .yes, s5Nr9Leben := .yes }).supported = true ∧
    (section5Nr9aRule { base with actAbroad := .yes, s5Nr9aKoerperlicheUnversehrtheit := .yes }).supported = true ∧
    (section5Nr10Rule { base with actAbroad := .yes, s5Nr10FalscheAussageMeineid := .yes }).supported = true ∧
    (section5Nr10aRule { base with actAbroad := .yes, s5Nr10aSportwettbetrug := .yes }).supported = true ∧
    (section5Nr11Rule { base with actAbroad := .yes, s5Nr11UmweltAWZ := .yes }).supported = true ∧
    (section5Nr11aRule { base with actAbroad := .yes, s5Nr11a328 := .yes }).supported = true ∧
    (section5Nr12Rule { base with actAbroad := .yes, s5Nr12DeutscherAmtstraeger := .yes }).supported = true ∧
    (section5Nr13Rule { base with actAbroad := .yes, s5Nr13AuslaendischerAmtstraeger := .yes }).supported = true ∧
    (section5Nr14Rule { base with actAbroad := .yes, s5Nr14GegenAmtstraeger := .yes }).supported = true ∧
    (section5Nr15Rule { base with actAbroad := .yes, s5Nr15StraftatenImAmt := .yes }).supported = true ∧
    (section5Nr16Rule { base with actAbroad := .yes, s5Nr16Mandatstraeger := .yes }).supported = true ∧
    (section5Nr17Rule { base with actAbroad := .yes, s5Nr17OrganGewebehandel := .yes }).supported = true ∧
    openBranch (section5Nr6Rule { base with actAbroad := .yes, s5Nr6PersoenlicheFreiheit := .unknown }) = true ∧
    (section5Nr2Rule { base with actAbroad := .yes, s5Nr2Hochverrat := .no }).supported = false ∧
    (section6Nr2Rule { base with actAbroad := .yes, s6Nr2KernenergieSprengstoffStrahlung := .yes }).supported = true ∧
    (section6Nr3Rule { base with actAbroad := .yes, s6Nr3LuftSeeverkehr := .yes }).supported = true ∧
    (section6Nr4Rule { base with actAbroad := .yes, s6Nr4Menschenhandel := .yes }).supported = true ∧
    (section6Nr5Rule { base with actAbroad := .yes, s6Nr5BetaeubungsmittelVertrieb := .yes }).supported = true ∧
    (section6Nr6Rule { base with actAbroad := .yes, s6Nr6PornographischeInhalte := .yes }).supported = true ∧
    (section6Nr7Rule { base with actAbroad := .yes, s6Nr7Faelschung := .yes }).supported = true ∧
    (section6Nr8Rule { base with actAbroad := .yes, s6Nr8Subventionsbetrug := .yes }).supported = true ∧
    (section6Nr9Rule { base with actAbroad := .yes, s6Nr9Abkommen := .yes }).supported = true ∧
    (abroadAgainstGermanRule { base with actAbroad := .yes, actAgainstGerman := .yes, punishableAtLocus := .yes }).supported = true ∧
    (abroadAgainstGermanRule { base with actAbroad := .yes, actAgainstGerman := .yes, locusNoCriminalJurisdiction := .yes }).supported = true ∧
    (abroadAgainstGermanRule { base with actAbroad := .yes, actAgainstGerman := .yes, punishableAtLocus := .no, locusNoCriminalJurisdiction := .no }).supported = false ∧
    openBranch (abroadAgainstGermanRule { base with actAbroad := .yes, actAgainstGerman := .yes, punishableAtLocus := .unknown, locusNoCriminalJurisdiction := .no }) = true ∧
    (abroadByGermanOffenderRule { base with actAbroad := .yes, punishableAtLocus := .yes, offenderGermanAtOrAfterAct := .yes }).supported = true ∧
    (abroadExtraditionBlockedRule { base with actAbroad := .yes, punishableAtLocus := .yes, offenderForeignExtraditionBlocked := .yes }).supported = true ∧
    (abroadByGermanOffenderRule { base with actAbroad := .yes, locusNoCriminalJurisdiction := .yes, offenderGermanAtOrAfterAct := .no }).supported = false := by
  decide

theorem timeAndPlaceCases :
    (timeByActionRule { base with actorOrParticipantActed := .yes }).supported = true ∧
    (timeByOmissionRule { base with omissionDutyAtTime := .yes }).supported = true ∧
    (timeByActionRule { base with actorOrParticipantActed := .no }).supported = false ∧
    (resultTimeRule { base with resultTimeEstablished := .yes }).supported = true ∧
    openBranch (resultTimeRule { base with resultTimeEstablished := .unknown }) = true ∧
    (locusByActionRule { base with actionPlaceEstablished := .yes }).supported = true ∧
    openBranch (locusByActionRule { base with actionPlaceEstablished := .unknown }) = true ∧
    (locusByResultRule { base with resultIntendedAtPlace := .yes }).supported = true ∧
    (locusByResultRule { base with resultOccurredAtPlace := .yes }).supported = true ∧
    (locusByResultRule { base with resultOccurredAtPlace := .no, resultIntendedAtPlace := .no }).supported = false ∧
    (participationLocusRule { base with participantActedAtPlace := .yes }).supported = true ∧
    (participationLocusRule { base with participationAtMainActPlace := .no, participantActedAtPlace := .no, participantIntendedMainActPlace := .no }).supported = false ∧
    (participationInlandRule { base with actAbroad := .yes, participantActedInland := .yes }).supported = true ∧
    (participationInlandRule { base with actAbroad := .yes, participantActedInland := .no }).supported = false := by
  decide

private def exampleCase (id description : String) (facts : Facts) : PackageCase :=
  { id, description, findings := (branches facts).map (Branch.map Outcome.text), asOf := some facts.asOf }

def package : Package := {
  id := "territorial-scope"
  title := "Räumliche und zeitliche Geltung des Strafrechts (§§ 3 bis 9 StGB)"
  cases := [
    exampleCase "ts-inland-action"
      "Der Täter hat im Inland gehandelt; der Handlungsort ist festgestellt."
      { base with actionInInland := .yes, actionPlaceEstablished := .yes },
    exampleCase "ts-inland-result"
      "Der zum Tatbestand gehörende Erfolg ist im Inland eingetreten; der Erfolgsort ist festgestellt."
      { base with resultInInland := .yes, resultOccurredAtPlace := .yes },
    exampleCase "ts-inland-open"
      "Ob der Täter im Inland gehandelt oder im Falle des Unterlassens im Inland handeln musste, ist ungeklärt."
      { base with actionInInland := .unknown },
    exampleCase "ts-ship-german-flag"
      "Die Tat wurde auf einem Schiff begangen, das zur Führung der Bundesflagge berechtigt ist."
      { base with actOnShip := .yes, shipEntitledGermanFlag := .yes },
    exampleCase "ts-ship-no-flag-refuted"
      "Die Tat wurde auf einem Schiff begangen, das nicht zur Führung der Bundesflagge berechtigt ist."
      { base with actOnShip := .yes, shipEntitledGermanFlag := .no },
    exampleCase "ts-aircraft-mark-open"
      "Die Tat wurde in einem Luftfahrzeug begangen; ob es zur Führung des Staatszugehörigkeitszeichens berechtigt ist, ist ungeklärt."
      { base with actInAircraft := .yes, aircraftEntitledGermanMark := .unknown },
    exampleCase "ts-aircraft-german-mark"
      "Die Tat wurde in einem Luftfahrzeug begangen, das zur Führung des Staatszugehörigkeitszeichens der Bundesrepublik Deutschland berechtigt ist."
      { base with actInAircraft := .yes, aircraftEntitledGermanMark := .yes },
    exampleCase "ts-s5-state-protection"
      "Die im Ausland begangenen Taten fallen unter die Nummern 2, 3 und 4 des § 5 (Hochverrat, Gefährdung des demokratischen Rechtsstaates einschließlich der Buchstaben a bis e, Landesverrat)."
      { base with actAbroad := .yes, s5Nr2Hochverrat := .yes, s5Nr3DemokratischerRechtsstaat := .yes, s5Nr4Landesverrat := .yes },
    exampleCase "ts-s5-defence-resistance-freedom"
      "Die im Ausland begangenen Taten fallen unter die Nummern 5, 5a und 6 des § 5 (Landesverteidigung, Widerstand gegen die Staatsgewalt und öffentliche Ordnung, persönliche Freiheit, jeweils einschließlich der Buchstaben)."
      { base with actAbroad := .yes, s5Nr5Landesverteidigung := .yes, s5Nr5aWiderstandOeffentlicheOrdnung := .yes, s5Nr6PersoenlicheFreiheit := .yes },
    exampleCase "ts-s5-secrets-sexual-life-body"
      "Die im Ausland begangenen Taten fallen unter die Nummern 7, 8, 9 und 9a des § 5 (Betriebsgeheimnisse, sexuelle Selbstbestimmung, Leben, körperliche Unversehrtheit, jeweils einschließlich der genannten Voraussetzungen)."
      { base with actAbroad := .yes, s5Nr7BetriebsGeheimnis := .yes, s5Nr8SexuelleSelbstbestimmung := .yes, s5Nr9Leben := .yes, s5Nr9aKoerperlicheUnversehrtheit := .yes },
    exampleCase "ts-s5-testimony-sport-environment"
      "Die im Ausland begangenen Taten fallen unter die Nummern 10, 10a, 11 und 11a des § 5 (falsche Aussage und Meineid, Sportwettbetrug, Umweltstraftaten in der ausschließlichen Wirtschaftszone, § 328)."
      { base with actAbroad := .yes, s5Nr10FalscheAussageMeineid := .yes, s5Nr10aSportwettbetrug := .yes, s5Nr11UmweltAWZ := .yes, s5Nr11a328 := .yes },
    exampleCase "ts-s5-officials-mandates-organs"
      "Die im Ausland begangenen Taten fallen unter die Nummern 12 bis 17 des § 5 (deutsche und ausländische Amtsträger, Taten gegen Amtsträger und Soldaten, Straftaten im Amt, Mandatsträgerbestechung, Organ- und Gewebehandel)."
      { base with actAbroad := .yes, s5Nr12DeutscherAmtstraeger := .yes, s5Nr13AuslaendischerAmtstraeger := .yes, s5Nr14GegenAmtstraeger := .yes, s5Nr15StraftatenImAmt := .yes, s5Nr16Mandatstraeger := .yes, s5Nr17OrganGewebehandel := .yes },
    exampleCase "ts-s5-catalog-open"
      "Die Tat wurde im Ausland begangen; ob sie unter Nummer 6 des § 5 fällt, ist ungeklärt."
      { base with actAbroad := .yes, s5Nr6PersoenlicheFreiheit := .unknown },
    exampleCase "ts-s6-nuclear-traffic"
      "Die im Ausland begangenen Taten fallen unter die Nummern 2 und 3 des § 6 (Kernenergie-, Sprengstoff- und Strahlungsverbrechen, Angriffe auf den Luft- und Seeverkehr)."
      { base with actAbroad := .yes, s6Nr2KernenergieSprengstoffStrahlung := .yes, s6Nr3LuftSeeverkehr := .yes },
    exampleCase "ts-s6-trafficking-falsification-subsidy"
      "Die im Ausland begangenen Taten fallen unter die Nummern 4 bis 9 des § 6 (Menschenhandel, Betäubungsmittelvertrieb, pornographische Inhalte, Fälschung, Subventionsbetrug, zwischenstaatliche Abkommen)."
      { base with actAbroad := .yes, s6Nr4Menschenhandel := .yes, s6Nr5BetaeubungsmittelVertrieb := .yes, s6Nr6PornographischeInhalte := .yes, s6Nr7Faelschung := .yes, s6Nr8Subventionsbetrug := .yes, s6Nr9Abkommen := .yes },
    exampleCase "ts-foreign-against-german-punishable-at-locus"
      "Die Tat wurde im Ausland gegen einen Deutschen begangen und ist am Tatort mit Strafe bedroht."
      { base with actAbroad := .yes, actAgainstGerman := .yes, punishableAtLocus := .yes },
    exampleCase "ts-foreign-against-german-no-jurisdiction"
      "Die Tat wurde im Ausland gegen einen Deutschen begangen; der Tatort unterliegt keiner Strafgewalt."
      { base with actAbroad := .yes, actAgainstGerman := .yes, locusNoCriminalJurisdiction := .yes },
    exampleCase "ts-foreign-against-german-not-punishable-refuted"
      "Die Tat wurde im Ausland gegen einen Deutschen begangen, ist am Tatort nicht mit Strafe bedroht und der Tatort unterliegt einer Strafgewalt."
      { base with actAbroad := .yes, actAgainstGerman := .yes, punishableAtLocus := .no, locusNoCriminalJurisdiction := .no },
    exampleCase "ts-foreign-against-german-locus-open"
      "Die Tat wurde im Ausland gegen einen Deutschen begangen; ob sie am Tatort mit Strafe bedroht ist, ist ungeklärt, und eine fehlende Strafgewalt am Tatort ist nicht belegt."
      { base with actAbroad := .yes, actAgainstGerman := .yes, punishableAtLocus := .unknown },
    exampleCase "ts-abroad-german-offender"
      "Die andere Tat wurde im Ausland begangen, ist am Tatort mit Strafe bedroht, und der Täter war zur Zeit der Tat Deutscher oder ist es nach der Tat geworden."
      { base with actAbroad := .yes, punishableAtLocus := .yes, offenderGermanAtOrAfterAct := .yes },
    exampleCase "ts-abroad-foreigner-extradition-blocked"
      "Die andere Tat wurde im Ausland begangen und ist am Tatort mit Strafe bedroht; der zur Zeit der Tat ausländische Täter ist im Inland betroffen und wird trotz zulässiger Auslieferung nicht ausgeliefert."
      { base with actAbroad := .yes, punishableAtLocus := .yes, offenderForeignExtraditionBlocked := .yes },
    exampleCase "ts-time-by-action"
      "Der Täter hat zu der festgestellten Handlungszeit gehandelt."
      { base with actorOrParticipantActed := .yes },
    exampleCase "ts-time-by-omission-result-later"
      "Der Täter hätte im Falle des Unterlassens zu der festgestellten Zeit handeln müssen; der Erfolg ist erst später zu einem festgestellten Zeitpunkt eingetreten."
      { base with omissionDutyAtTime := .yes, resultTimeEstablished := .yes, resultAt := 15 },
    exampleCase "ts-locus-intended-result"
      "Der Erfolg sollte nach der Vorstellung des Täters an einem feststehenden Ort eintreten; ein im Inland liegender Erfolgsort ist nicht festgestellt."
      { base with resultIntendedAtPlace := .yes },
    exampleCase "ts-participation-locus-and-inland-action"
      "Der Teilnehmer hat an einem feststehenden Ort an der im Ausland begangenen Haupttat im Inland gehandelt."
      { base with actAbroad := .yes, participantActedAtPlace := .yes, participantActedInland := .yes }] }

end GermanLegalLean.StGB.TerritorialScope
