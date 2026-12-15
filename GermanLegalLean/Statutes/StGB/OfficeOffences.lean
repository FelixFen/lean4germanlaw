import GermanLegalLean.Statutes.StGB.Mitigation

namespace GermanLegalLean.StGB.OfficeOffences

open BGB (Branch Package PackageCase)
open Mitigation (Range)

abbrev s335a_1 := "stgb.335a.1.1.equation-scope-future-act-and-offence"
abbrev s335a_1n1 := "stgb.335a.1.1.1.member-of-a-foreign-or-international-court-equals-a-judge"
abbrev s335a_1n2 := "stgb.335a.1.1.2.persons-equated-with-another-official"
abbrev s335a_1n2a := "stgb.335a.1.1.2.a.servant-or-commissioned-person-of-a-foreign-state"
abbrev s335a_1n2b := "stgb.335a.1.1.2.b.servant-or-commissioned-person-of-an-international-organisation"
abbrev s335a_1n2c := "stgb.335a.1.1.2.c.soldier-of-a-foreign-state-or-commissioned-soldier"
abbrev s335a_2 := "stgb.335a.2.1.equation-scope-future-service-act-international-criminal-court"
abbrev s335a_2n1 := "stgb.335a.2.1.1.member-of-the-international-criminal-court-equals-a-judge"
abbrev s335a_2n2 := "stgb.335a.2.1.2.servant-of-the-international-criminal-court-equals-an-official"
abbrev s335a_3 := "stgb.335a.3.1.equation-scope-future-service-act-allied-forces"
abbrev s335a_3n1 := "stgb.335a.3.1.1.soldier-of-stationed-allied-forces-equals-a-german-soldier"
abbrev s335a_3n2 := "stgb.335a.3.1.2.servant-of-the-allied-forces-equals-an-official"
abbrev s335a_3n3 := "stgb.335a.3.1.3.formally-obliged-person-at-the-allied-forces"
abbrev s336_perform := "stgb.336.1.performing-an-official-or-judicial-act"
abbrev s336_omit := "stgb.336.1.omission-equals-performance"
abbrev s337_a := "stgb.337.1.arbitrator-fee-is-a-benefit-only-if-hidden"
abbrev s337_take := "stgb.337.1.arbitrator-demands-or-accepts-behind-the-others-back"
abbrev s337_give := "stgb.337.1.party-offers-or-grants-behind-the-others-back"
abbrev s339_who := "stgb.339.1.judge-other-official-or-arbitrator"
abbrev s339_act := "stgb.339.1.bending-the-law-in-conducting-or-deciding-a-case"
abbrev s339_pun := "stgb.339.1.punishment-for-perverting-the-course-of-justice"
abbrev s340_subj := "stgb.340.1.1.official-during-or-in-relation-to-service"
abbrev s340_bh := "stgb.340.1.1.committing-or-allowing-a-bodily-harm"
abbrev s340_pun := "stgb.340.1.1.punishment-for-bodily-harm-in-office"
abbrev s340_minor := "stgb.340.1.2.minor-case"
abbrev s340_att := "stgb.340.2.1.attempt-punishable"
abbrev s340_ext := "stgb.340.3.1.sections-224-to-229-apply-correspondingly"
abbrev s343_subj := "stgb.343.1.1.official-called-to-take-part-in-a-proceeding"
abbrev s343_n1 := "stgb.343.1.1.1.criminal-proceeding-or-custody-proceeding"
abbrev s343_n2 := "stgb.343.1.1.2.fine-proceeding"
abbrev s343_n3 := "stgb.343.1.1.3.disciplinary-or-professional-court-proceeding"
abbrev s343_means := "stgb.343.1.1.mistreating-using-or-threatening-violence-or-tormenting"
abbrev s343_purpose := "stgb.343.1.1.purpose-of-compelling-a-statement-or-omission"
abbrev s343_pun := "stgb.343.1.1.punishment-for-extorting-a-statement"
abbrev s343_minor := "stgb.343.2.1.minor-case"
abbrev s344_1a := "stgb.344.1.1.official-in-a-criminal-proceeding"
abbrev s344_1b := "stgb.344.1.1.prosecuting-or-working-towards-prosecution-of-an-innocent"
abbrev s344_1p := "stgb.344.1.1.punishment-for-persecuting-the-innocent"
abbrev s344_1m := "stgb.344.1.1.minor-case"
abbrev s344_1s2 := "stgb.344.1.2.official-in-a-custody-proceeding"
abbrev s344_2a := "stgb.344.2.1.official-in-a-proceeding-for-a-non-custodial-measure"
abbrev s344_2b := "stgb.344.2.1.prosecuting-a-person-who-may-not-be-prosecuted"
abbrev s344_2p := "stgb.344.2.1.punishment-for-persecution-in-a-measure-proceeding"
abbrev s344_2s2 := "stgb.344.2.2.sentence-1-applies-to-further-proceedings"
abbrev s344_2n1 := "stgb.344.2.2.1.fine-proceeding"
abbrev s344_2n2 := "stgb.344.2.2.2.disciplinary-or-professional-court-proceeding"
abbrev s344_2att := "stgb.344.2.3.attempt-punishable"
abbrev s345_1a := "stgb.345.1.1.official-called-to-take-part-in-enforcing-a-custodial-sanction"
abbrev s345_1b := "stgb.345.1.1.enforcing-a-sanction-that-may-not-be-enforced"
abbrev s345_1p := "stgb.345.1.1.punishment-for-enforcement-against-the-innocent"
abbrev s345_1m := "stgb.345.1.1.minor-case"
abbrev s345_2 := "stgb.345.2.1.reckless-enforcement"
abbrev s345_3a := "stgb.345.3.1.enforcement-of-another-sanction-apart-from-paragraph-1"
abbrev s345_3b := "stgb.345.3.1.enforcing-a-sanction-or-measure-that-may-not-be-enforced"
abbrev s345_3p := "stgb.345.3.1.punishment-for-enforcing-a-sanction-or-measure"
abbrev s345_3s2 := "stgb.345.3.2.equal-punishment-for-further-consequences"
abbrev s345_3n1 := "stgb.345.3.2.1.youth-detention"
abbrev s345_3n2 := "stgb.345.3.2.2.fine-or-ancillary-consequence-under-administrative-offences-law"
abbrev s345_3n3 := "stgb.345.3.2.3.regulatory-fine-or-coercive-detention"
abbrev s345_3n4 := "stgb.345.3.2.4.disciplinary-or-professional-court-measure"
abbrev s345_3t := "stgb.345.3.2.enforcing-such-a-consequence-though-it-may-not-be-enforced"
abbrev s345_3att := "stgb.345.3.3.attempt-punishable"
abbrev s348_subj := "stgb.348.1.1.official-authorised-to-draw-up-public-documents"
abbrev s348_cert := "stgb.348.1.1.falsely-certifying-a-legally-relevant-fact"
abbrev s348_entry := "stgb.348.1.1.falsely-entering-in-public-registers-books-or-files"
abbrev s348_pun := "stgb.348.1.1.punishment-for-falsification-in-office"
abbrev s348_att := "stgb.348.2.1.attempt-punishable"
abbrev s352_subj := "stgb.352.1.1.official-lawyer-or-counsel-collecting-fees-for-own-benefit"
abbrev s352_act := "stgb.352.1.1.collecting-fees-known-not-to-be-owed"
abbrev s352_pun := "stgb.352.1.1.punishment-for-overcharging-fees"
abbrev s352_att := "stgb.352.2.1.attempt-punishable"
abbrev s353_subj := "stgb.353.1.1.official-collecting-levies-for-a-public-fund"
abbrev s353_collect := "stgb.353.1.1.collecting-levies-known-not-to-be-owed"
abbrev s353_retain := "stgb.353.1.1.not-paying-the-unlawfully-collected-amount-into-the-fund"
abbrev s353_pun := "stgb.353.1.1.punishment-for-overcharging-levies"
abbrev s353_2 := "stgb.353.2.1.unlawful-deductions-from-official-payments"
abbrev s353a_subj := "stgb.353a.1.1.representing-the-federal-republic-towards-foreign-bodies"
abbrev s353a_instr := "stgb.353a.1.1.acting-against-an-official-instruction"
abbrev s353a_report := "stgb.353a.1.1.untrue-reports-with-intent-to-mislead-the-federal-government"
abbrev s353a_pun := "stgb.353a.1.1.punishment-for-breach-of-trust-in-the-foreign-service"
abbrev s353a_auth := "stgb.353a.2.1.prosecution-only-with-authorisation-of-the-federal-government"

/-- Strafrahmen in Monaten Freiheitsstrafe, gegebenenfalls mit Geldstrafe. -/
def oneYearOrFine : Range := { maxMonths := 12, fineMaxRates := some 360 }
def fiveYearsOrFine : Range := { maxMonths := 60, fineMaxRates := some 360 }
/-- § 339: ein Jahr bis fünf Jahre. -/
def oneToFive : Range := { minMonths := 12, maxMonths := 60 }
/-- §§ 340 Abs. 1, 344 Abs. 1 und 2 (minder schwer), 345 Abs. 3, 353: drei Monate bis fünf Jahre. -/
def threeMonthsToFive : Range := { minMonths := 3, maxMonths := 60 }
/-- § 343 Abs. 2: sechs Monate bis fünf Jahre. -/
def sixMonthsToFive : Range := { minMonths := 6, maxMonths := 60 }
/-- §§ 343 Abs. 1, 344 Abs. 1, 345 Abs. 1: ein Jahr bis zehn Jahre. -/
def oneToTen : Range := { minMonths := 12, maxMonths := 120 }

structure Act where
  actor : String
  /-- Vorsatz hinsichtlich der Tat. -/
  intent : Evidence := .unknown
  aims : Evidence := .unknown
  begun : Evidence := .unknown
  completed : Evidence := .unknown
  minor : Evidence := .unknown
  /-- Amtsträger nach § 11 Abs. 1 Nr. 2. -/
  official : Evidence := .unknown
  judge : Evidence := .unknown
  arbitrator : Evidence := .unknown
  -- § 335a
  futureAct : Evidence := .unknown
  tgt1 : Evidence := .unknown
  tgt2 : Evidence := .unknown
  tgt3 : Evidence := .unknown
  foreignCourt : Evidence := .unknown
  foreignServant : Evidence := .unknown
  foreignCommissioned : Evidence := .unknown
  intlServant : Evidence := .unknown
  intlCommissioned : Evidence := .unknown
  foreignSoldier : Evidence := .unknown
  intlSoldier : Evidence := .unknown
  iccMember : Evidence := .unknown
  iccServant : Evidence := .unknown
  natoSoldier : Evidence := .unknown
  natoInland : Evidence := .unknown
  natoServant : Evidence := .unknown
  natoEmployed : Evidence := .unknown
  natoPledged : Evidence := .unknown
  -- §§ 336, 337
  inScope : Evidence := .unknown
  performs : Evidence := .unknown
  omits : Evidence := .unknown
  fee : Evidence := .unknown
  takesBehind : Evidence := .unknown
  givesBehind : Evidence := .unknown
  -- § 339
  leadsCase : Evidence := .unknown
  partyEffect : Evidence := .unknown
  bendsLaw : Evidence := .unknown
  -- § 340
  inService : Evidence := .unknown
  relatedToService : Evidence := .unknown
  bodilyHarm : Evidence := .unknown
  commitsBH : Evidence := .unknown
  letsBH : Evidence := .unknown
  bh224 : Evidence := .unknown
  -- § 343
  partCrim : Evidence := .unknown
  partFine : Evidence := .unknown
  partDisc : Evidence := .unknown
  mistreats : Evidence := .unknown
  violence : Evidence := .unknown
  threatens : Evidence := .unknown
  tortures : Evidence := .unknown
  coercePurpose : Evidence := .unknown
  -- § 344
  partCrimProc : Evidence := .unknown
  partCustody : Evidence := .unknown
  partMeasure : Evidence := .unknown
  purposely : Evidence := .unknown
  knowingly : Evidence := .unknown
  innocent : Evidence := .unknown
  immune : Evidence := .unknown
  prosecutes : Evidence := .unknown
  worksToward : Evidence := .unknown
  -- § 345
  partExecDepriv : Evidence := .unknown
  partExecOther : Evidence := .unknown
  partYA : Evidence := .unknown
  partFineEnf : Evidence := .unknown
  partOrderEnf : Evidence := .unknown
  partDiscEnf : Evidence := .unknown
  executes : Evidence := .unknown
  notAllowed : Evidence := .unknown
  reckless : Evidence := .unknown
  coveredAbs1 : Evidence := .unknown
  -- § 348
  authorised : Evidence := .unknown
  competent : Evidence := .unknown
  legalFact : Evidence := .unknown
  falselyCertifies : Evidence := .unknown
  falselyEntersRecord : Evidence := .unknown
  -- §§ 352, 353
  lawyer : Evidence := .unknown
  legalCounsel : Evidence := .unknown
  mustCollectOwn : Evidence := .unknown
  collects : Evidence := .unknown
  knowsNotOwed : Evidence := .unknown
  mustLevy : Evidence := .unknown
  notRemitted : Evidence := .unknown
  payout : Evidence := .unknown
  deducts : Evidence := .unknown
  billsComplete : Evidence := .unknown
  -- § 353a
  represents : Evidence := .unknown
  violates : Evidence := .unknown
  falseReport : Evidence := .unknown
  misleadIntent : Evidence := .unknown
  authorisation : Evidence := .unknown
  deriving Repr

private def f (label : String) (e : Evidence) (src : String) : Guard := Guard.fact label e [src]

def Act.vors (h : Act) (s : String) : Guard := f "Vorsatz" h.intent s
def Act.minorCase (h : Act) (s : String) : Guard := f "Minder schwerer Fall" h.minor s
def Act.officialG (h : Act) (s : String) : Guard := f "Amtsträger (§ 11 Abs. 1 Nr. 2)" h.official s
/-- Versuch: Tatentschluss, unmittelbares Ansetzen und festgestelltes Fehlen der Vollendung. -/
def Act.attemptOf (h : Act) (subject : Guard) (s : String) : Guard := .all [subject, h.vors s,
  f "Der Täter will die Tat begehen" h.aims s,
  f "Setzt nach seiner Vorstellung unmittelbar dazu an" h.begun s,
  .neg (f "Die Tat ist vollendet" h.completed s)]

-- § 335a Abs. 1: ausländische und internationale Bedienstete bei künftiger Handlung
def Act.base1 (h : Act) (s : String) : Guard := .all [
  f "Die Tat bezieht sich auf eine künftige richterliche Handlung oder Diensthandlung" h.futureAct s,
  f "Tat nach § 331 Abs. 2, § 332, § 333 Abs. 2 oder § 334 (auch in Verbindung mit § 335)" h.tgt1 s]
def Act.judge1 (h : Act) (s : String) : Guard := .all [h.base1 s,
  f "Mitglied eines ausländischen oder internationalen Gerichts" h.foreignCourt s]
def Act.n2a_335a (h : Act) (s : String) : Guard := .all [h.base1 s, .any [
  f "Bediensteter eines ausländischen Staates" h.foreignServant s,
  f "Mit öffentlichen Aufgaben für einen ausländischen Staat beauftragte Person" h.foreignCommissioned s]]
def Act.n2b_335a (h : Act) (s : String) : Guard := .all [h.base1 s, .any [
  f "Bediensteter einer internationalen Organisation" h.intlServant s,
  f "Mit Aufgaben einer internationalen Organisation beauftragte Person" h.intlCommissioned s]]
def Act.n2c_335a (h : Act) (s : String) : Guard := .all [h.base1 s, .any [
  f "Soldat eines ausländischen Staates" h.foreignSoldier s,
  f "Mit Aufgaben einer internationalen Organisation beauftragter Soldat" h.intlSoldier s]]
def Act.official1 (h : Act) (s : String) : Guard := .any [h.n2a_335a s, h.n2b_335a s, h.n2c_335a s]
-- § 335a Abs. 2: Internationaler Strafgerichtshof
def Act.base2 (h : Act) (s : String) : Guard := .all [
  f "Die Tat bezieht sich auf eine künftige Diensthandlung" h.futureAct s,
  f "Tat nach § 331 Abs. 1 oder 3 oder § 333 Abs. 1 oder 3" h.tgt2 s]
def Act.judge2 (h : Act) (s : String) : Guard := .all [h.base2 s,
  f "Mitglied des Internationalen Strafgerichtshofes" h.iccMember s]
def Act.official2 (h : Act) (s : String) : Guard := .all [h.base2 s,
  f "Bediensteter des Internationalen Strafgerichtshofes" h.iccServant s]
-- § 335a Abs. 3: Truppen der nichtdeutschen NATO-Vertragsstaaten
def Act.base3 (h : Act) (s : String) : Guard := .all [
  f "Die Tat bezieht sich auf eine künftige Diensthandlung" h.futureAct s,
  f "Tat nach § 333 Abs. 1 oder 3" h.tgt3 s]
def Act.soldier3 (h : Act) (s : String) : Guard := .all [h.base3 s,
  f "Soldat der in Deutschland stationierten Truppen nichtdeutscher Vertragsstaaten des Nordatlantikpaktes" h.natoSoldier s,
  f "Hält sich zur Zeit der Tat im Inland auf" h.natoInland s]
def Act.official3 (h : Act) (s : String) : Guard := .all [h.base3 s,
  f "Bediensteter dieser Truppen" h.natoServant s]
def Act.obliged3 (h : Act) (s : String) : Guard := .all [h.base3 s,
  f "Bei den Truppen beschäftigt oder für sie tätig" h.natoEmployed s,
  f "Auf Anweisung einer höheren Dienststelle der Truppen zur gewissenhaften Erfüllung förmlich verpflichtet" h.natoPledged s]

-- § 336
def Act.scope336 (h : Act) (s : String) : Guard := f "Handlung im Sinne der §§ 331 bis 335a" h.inScope s
def Act.perform336 (h : Act) (s : String) : Guard := .all [h.scope336 s,
  f "Vornahme einer Diensthandlung oder einer richterlichen Handlung" h.performs s]
def Act.omit336 (h : Act) (s : String) : Guard := .all [h.scope336 s,
  f "Unterlassen der Handlung" h.omits s]
def Act.equated336 (h : Act) (s : String) : Guard := .any [h.perform336 s, h.omit336 s]

-- § 337
def Act.fee337 (h : Act) (s : String) : Guard := .all [
  f "Schiedsrichter" h.arbitrator s, f "Vergütung des Schiedsrichters" h.fee s]
def Act.takes337 (h : Act) (s : String) : Guard := .all [h.fee337 s,
  f "Der Schiedsrichter fordert, lässt sich versprechen oder nimmt an – von einer Partei hinter dem Rücken der anderen" h.takesBehind s]
def Act.gives337 (h : Act) (s : String) : Guard := .all [h.fee337 s,
  f "Eine Partei bietet an, verspricht oder gewährt – hinter dem Rücken der anderen" h.givesBehind s]
def Act.benefit337 (h : Act) (s : String) : Guard := .any [h.takes337 s, h.gives337 s]

-- § 339
def Act.who339 (h : Act) (s : String) : Guard := .any [
  f "Richter" h.judge s, f "Anderer Amtsträger" h.official s, f "Schiedsrichter" h.arbitrator s]
def Act.act339 (h : Act) (s : String) : Guard := .all [
  f "Bei der Leitung oder Entscheidung einer Rechtssache" h.leadsCase s,
  f "Zugunsten oder zum Nachteil einer Partei" h.partyEffect s,
  f "Beugung des Rechts" h.bendsLaw s]
def Act.abs1_339 (h : Act) (s : String) : Guard := .all [h.vors s, h.who339 s, h.act339 s]

-- § 340
def Act.subj340 (h : Act) (s : String) : Guard := .all [h.officialG s, .any [
  f "Während der Ausübung seines Dienstes" h.inService s,
  f "In Beziehung auf seinen Dienst" h.relatedToService s]]
def Act.bh340 (h : Act) (s : String) : Guard := .all [f "Körperverletzung" h.bodilyHarm s, .any [
  f "Begeht die Körperverletzung" h.commitsBH s, f "Lässt die Körperverletzung begehen" h.letsBH s]]
def Act.abs1_340 (h : Act) (s : String) : Guard := .all [h.vors s, h.subj340 s, h.bh340 s]
def Act.minor340 (h : Act) (s : String) : Guard := .all [h.abs1_340 s, h.minorCase s]
def Act.ext340 (h : Act) (s : String) : Guard := .all [h.abs1_340 s,
  f "Es liegt ein Fall der §§ 224 bis 229 vor" h.bh224 s]

-- § 343
def Act.n1_343 (h : Act) (s : String) : Guard := .all [h.officialG s,
  f "Zur Mitwirkung an einem Strafverfahren oder Verfahren zur Anordnung einer behördlichen Verwahrung berufen" h.partCrim s]
def Act.n2_343 (h : Act) (s : String) : Guard := .all [h.officialG s,
  f "Zur Mitwirkung an einem Bußgeldverfahren berufen" h.partFine s]
def Act.n3_343 (h : Act) (s : String) : Guard := .all [h.officialG s,
  f "Zur Mitwirkung an einem Disziplinarverfahren oder ehren- oder berufsgerichtlichen Verfahren berufen" h.partDisc s]
def Act.subj343 (h : Act) (s : String) : Guard := .any [h.n1_343 s, h.n2_343 s, h.n3_343 s]
def Act.means343 (h : Act) (s : String) : Guard := .any [
  f "Misshandelt einen anderen körperlich" h.mistreats s,
  f "Wendet sonst Gewalt gegen ihn an" h.violence s,
  f "Droht ihm Gewalt an" h.threatens s,
  f "Quält ihn seelisch" h.tortures s]
def Act.purpose343 (h : Act) (s : String) : Guard :=
  f "Um ihn zu nötigen, in dem Verfahren etwas auszusagen oder zu erklären oder dies zu unterlassen" h.coercePurpose s
def Act.abs1_343 (h : Act) (s : String) : Guard := .all [h.vors s, h.subj343 s, h.means343 s, h.purpose343 s]
def Act.minor343 (h : Act) (s : String) : Guard := .all [h.abs1_343 s, h.minorCase s]

-- § 344
def Act.crim344 (h : Act) (s : String) : Guard := .all [h.officialG s,
  f "Zur Mitwirkung an einem Strafverfahren berufen (nicht: Verfahren zur Anordnung einer nicht freiheitsentziehenden Maßnahme)" h.partCrimProc s]
def Act.custody344 (h : Act) (s : String) : Guard := .all [h.officialG s,
  f "Zur Mitwirkung an einem Verfahren zur Anordnung einer behördlichen Verwahrung berufen" h.partCustody s]
def Act.measure344 (h : Act) (s : String) : Guard := .all [h.officialG s,
  f "Zur Mitwirkung an einem Verfahren zur Anordnung einer nicht freiheitsentziehenden Maßnahme berufen" h.partMeasure s]
def Act.fine344 (h : Act) (s : String) : Guard := .all [h.officialG s,
  f "Zur Mitwirkung an einem Bußgeldverfahren berufen" h.partFine s]
def Act.disc344 (h : Act) (s : String) : Guard := .all [h.officialG s,
  f "Zur Mitwirkung an einem Disziplinarverfahren oder ehren- oder berufsgerichtlichen Verfahren berufen" h.partDisc s]
def Act.dolus344 (h : Act) (s : String) : Guard := .any [
  f "Handelt absichtlich" h.purposely s, f "Handelt wissentlich" h.knowingly s]
def Act.pros344 (h : Act) (s : String) : Guard := .any [
  f "Verfolgt strafrechtlich" h.prosecutes s, f "Wirkt auf eine solche Verfolgung hin" h.worksToward s]
def Act.act1_344 (h : Act) (s : String) : Guard := .all [h.dolus344 s, .any [
  f "Unschuldiger" h.innocent s,
  f "Jemand, der sonst nach dem Gesetz nicht strafrechtlich verfolgt werden darf" h.immune s], h.pros344 s]
def Act.act2_344 (h : Act) (s : String) : Guard := .all [h.dolus344 s,
  f "Jemand, der nach dem Gesetz nicht strafrechtlich verfolgt werden darf" h.immune s, h.pros344 s]
def Act.abs1_344 (h : Act) (s : String) : Guard := .all [h.crim344 s, h.act1_344 s]
def Act.abs1s2_344 (h : Act) (s : String) : Guard := .all [h.custody344 s, h.act1_344 s]
def Act.abs2_344 (h : Act) (s : String) : Guard := .all [h.measure344 s, h.act2_344 s]
def Act.n1_344 (h : Act) (s : String) : Guard := .all [h.fine344 s, h.act2_344 s]
def Act.n2_344 (h : Act) (s : String) : Guard := .all [h.disc344 s, h.act2_344 s]
def Act.minor344 (h : Act) (s : String) : Guard := .all [h.abs1_344 s, h.minorCase s]
def Act.subj344b (h : Act) (s : String) : Guard := .any [h.measure344 s, h.fine344 s, h.disc344 s]

-- § 345
def Act.depriv345 (h : Act) (s : String) : Guard := .all [h.officialG s,
  f "Zur Mitwirkung bei der Vollstreckung einer Freiheitsstrafe, freiheitsentziehenden Maßregel oder behördlichen Verwahrung berufen" h.partExecDepriv s]
def Act.exec345 (h : Act) (s : String) : Guard := .all [
  f "Vollstreckt" h.executes s,
  f "Die Rechtsfolge darf nach dem Gesetz nicht vollstreckt werden" h.notAllowed s]
def Act.abs1_345 (h : Act) (s : String) : Guard := .all [h.vors s, h.depriv345 s, h.exec345 s]
def Act.minor345 (h : Act) (s : String) : Guard := .all [h.abs1_345 s, h.minorCase s]
def Act.abs2_345 (h : Act) (s : String) : Guard := .all [.neg (h.vors s), h.depriv345 s, h.exec345 s,
  f "Handelt leichtfertig" h.reckless s]
def Act.other345 (h : Act) (s : String) : Guard := .all [h.officialG s,
  f "Zur Mitwirkung bei der Vollstreckung einer Strafe oder Maßnahme (§ 11 Abs. 1 Nr. 8) berufen" h.partExecOther s]
def Act.abs3s1_345 (h : Act) (s : String) : Guard := .all [h.vors s,
  .neg (f "Fall des Absatzes 1" h.coveredAbs1 s), h.other345 s, h.exec345 s]
def Act.n1_345 (h : Act) (s : String) : Guard := .all [h.officialG s,
  f "Zur Mitwirkung bei der Vollstreckung eines Jugendarrestes berufen" h.partYA s]
def Act.n2_345 (h : Act) (s : String) : Guard := .all [h.officialG s,
  f "Zur Mitwirkung bei der Vollstreckung einer Geldbuße oder Nebenfolge nach dem Ordnungswidrigkeitenrecht berufen" h.partFineEnf s]
def Act.n3_345 (h : Act) (s : String) : Guard := .all [h.officialG s,
  f "Zur Mitwirkung bei der Vollstreckung eines Ordnungsgeldes oder einer Ordnungshaft berufen" h.partOrderEnf s]
def Act.n4_345 (h : Act) (s : String) : Guard := .all [h.officialG s,
  f "Zur Mitwirkung bei der Vollstreckung einer Disziplinarmaßnahme oder ehren- oder berufsgerichtlichen Maßnahme berufen" h.partDiscEnf s]
def Act.subj345b (h : Act) (s : String) : Guard := .any [h.n1_345 s, h.n2_345 s, h.n3_345 s, h.n4_345 s]
def Act.abs3s2_345 (h : Act) (s : String) : Guard := .all [h.vors s, h.subj345b s, h.exec345 s]
def Act.subj345c (h : Act) (s : String) : Guard := .any [h.other345 s, h.subj345b s]

-- § 348
def Act.subj348 (h : Act) (s : String) : Guard := .all [h.officialG s,
  f "Zur Aufnahme öffentlicher Urkunden befugt" h.authorised s,
  f "Innerhalb seiner Zuständigkeit" h.competent s]
def Act.fact348 (h : Act) (s : String) : Guard := f "Rechtlich erhebliche Tatsache" h.legalFact s
def Act.cert348 (h : Act) (s : String) : Guard := .all [h.fact348 s, f "Beurkundet falsch" h.falselyCertifies s]
def Act.entry348 (h : Act) (s : String) : Guard := .all [h.fact348 s,
  f "Trägt in öffentliche Register, Bücher oder Dateien falsch ein oder gibt falsch ein" h.falselyEntersRecord s]
def Act.abs1_348 (h : Act) (s : String) : Guard := .all [h.vors s, h.subj348 s, .any [h.cert348 s, h.entry348 s]]

-- § 352
def Act.subj352 (h : Act) (s : String) : Guard := .all [
  .any [h.officialG s, f "Anwalt" h.lawyer s, f "Sonstiger Rechtsbeistand" h.legalCounsel s],
  f "Hat Gebühren oder andere Vergütungen für amtliche Verrichtungen zu seinem Vorteil zu erheben" h.mustCollectOwn s]
def Act.act352 (h : Act) (s : String) : Guard := .all [
  f "Erhebt Gebühren oder Vergütungen" h.collects s,
  f "Weiß, dass der Zahlende sie überhaupt nicht oder nur in geringerem Betrag schuldet" h.knowsNotOwed s]
def Act.abs1_352 (h : Act) (s : String) : Guard := .all [h.vors s, h.subj352 s, h.act352 s]

-- § 353
def Act.subj353 (h : Act) (s : String) : Guard := .all [h.officialG s,
  f "Hat Steuern, Gebühren oder andere Abgaben für eine öffentliche Kasse zu erheben" h.mustLevy s]
def Act.collect353 (h : Act) (s : String) : Guard := .all [
  f "Erhebt Abgaben" h.collects s,
  f "Weiß, dass der Zahlende sie überhaupt nicht oder nur in geringerem Betrag schuldet" h.knowsNotOwed s]
def Act.retain353 (h : Act) (s : String) : Guard :=
  f "Bringt das rechtswidrig Erhobene ganz oder zum Teil nicht zur Kasse" h.notRemitted s
def Act.abs1_353 (h : Act) (s : String) : Guard := .all [h.vors s, h.subj353 s, h.collect353 s, h.retain353 s]
def Act.abs2_353 (h : Act) (s : String) : Guard := .all [h.vors s, h.officialG s,
  f "Bei amtlichen Ausgaben an Geld oder Naturalien" h.payout s,
  f "Macht dem Empfänger rechtswidrig Abzüge" h.deducts s,
  f "Stellt die Ausgaben als vollständig geleistet in Rechnung" h.billsComplete s]

-- § 353a
def Act.rep353a (h : Act) (s : String) : Guard :=
  f "Bei der Vertretung der Bundesrepublik Deutschland gegenüber einer fremden Regierung, einer Staatengemeinschaft oder einer zwischenstaatlichen Einrichtung" h.represents s
def Act.violate353a (h : Act) (s : String) : Guard := f "Handelt einer amtlichen Anweisung zuwider" h.violates s
def Act.report353a (h : Act) (s : String) : Guard := .all [
  f "In der Absicht, die Bundesregierung irrezuleiten" h.misleadIntent s,
  f "Erstattet unwahre Berichte tatsächlicher Art" h.falseReport s]
def Act.abs1_353a (h : Act) (s : String) : Guard := .all [h.vors s, h.rep353a s, .any [h.violate353a s, h.report353a s]]
def Act.prosecutable353a (h : Act) (s : String) : Guard := .all [h.abs1_353a s,
  f "Ermächtigung der Bundesregierung liegt vor" h.authorisation s]

def Act.findings (h : Act) : List (Branch String) :=
  let b := fun (id src : String) (out : String) (g : Guard) => (⟨id, [src], h.actor, out, g, none⟩ : Branch String)
  let t := fun (name : String) (r : Range) => s!"{name}: {r.text}"
  [b "stgb-335a-1" s335a_1 ("Gleichstellung bei einer Tat zu einer künftigen richterlichen Handlung oder Diensthandlung (Absatz 1)") (h.base1 s335a_1),
   b "stgb-335a-1n1" s335a_1n1 ("Mitglied eines ausländischen oder internationalen Gerichts steht einem Richter gleich") (h.judge1 s335a_1n1),
   b "stgb-335a-1n2" s335a_1n2 ("Gleichstellung mit einem sonstigen Amtsträger (Absatz 1)") (h.official1 s335a_1n2),
   b "stgb-335a-1n2a" s335a_1n2a ("Bediensteter oder beauftragte Person eines ausländischen Staates") (h.n2a_335a s335a_1n2a),
   b "stgb-335a-1n2b" s335a_1n2b ("Bediensteter oder beauftragte Person einer internationalen Organisation") (h.n2b_335a s335a_1n2b),
   b "stgb-335a-1n2c" s335a_1n2c ("Soldat eines ausländischen Staates oder beauftragter Soldat") (h.n2c_335a s335a_1n2c),
   b "stgb-335a-2" s335a_2 ("Gleichstellung bei einer Tat zu einer künftigen Diensthandlung (Absatz 2)") (h.base2 s335a_2),
   b "stgb-335a-2n1" s335a_2n1 ("Mitglied des Internationalen Strafgerichtshofes steht einem Richter gleich") (h.judge2 s335a_2n1),
   b "stgb-335a-2n2" s335a_2n2 ("Bediensteter des Internationalen Strafgerichtshofes steht einem sonstigen Amtsträger gleich") (h.official2 s335a_2n2),
   b "stgb-335a-3" s335a_3 ("Gleichstellung bei Vorteilsgewährung zu einer künftigen Diensthandlung (Absatz 3)") (h.base3 s335a_3),
   b "stgb-335a-3n1" s335a_3n1 ("Soldat der stationierten Truppen steht einem Soldaten der Bundeswehr gleich") (h.soldier3 s335a_3n1),
   b "stgb-335a-3n2" s335a_3n2 ("Bediensteter dieser Truppen steht einem sonstigen Amtsträger gleich") (h.official3 s335a_3n2),
   b "stgb-335a-3n3" s335a_3n3 ("Förmlich verpflichtete Person steht einem für den öffentlichen Dienst besonders Verpflichteten gleich") (h.obliged3 s335a_3n3),
   b "stgb-336-perform" s336_perform ("Vornahme der Diensthandlung oder richterlichen Handlung im Sinne der §§ 331 bis 335a") (h.perform336 s336_perform),
   b "stgb-336-omit" s336_omit ("Das Unterlassen der Handlung steht der Vornahme gleich") (h.equated336 s336_omit),
   b "stgb-337-a" s337_a ("Vergütung des Schiedsrichters als Vorteil im Sinne der §§ 331 bis 335") (h.benefit337 s337_a),
   b "stgb-337-take" s337_take ("Schiedsrichter fordert oder nimmt die Vergütung hinter dem Rücken der anderen Partei") (h.takes337 s337_take),
   b "stgb-337-give" s337_give ("Partei bietet die Vergütung hinter dem Rücken der anderen Partei an oder gewährt sie") (h.gives337 s337_give),
   b "stgb-339-who" s339_who ("Richter, anderer Amtsträger oder Schiedsrichter") (h.who339 s339_who),
   b "stgb-339-act" s339_act ("Beugung des Rechts bei der Leitung oder Entscheidung einer Rechtssache") (h.act339 s339_act),
   b "stgb-339-pun" s339_pun (t "Rechtsbeugung" oneToFive) (h.abs1_339 s339_pun),
   b "stgb-340-subj" s340_subj ("Amtsträger während oder in Beziehung auf seinen Dienst") (h.subj340 s340_subj),
   b "stgb-340-bh" s340_bh ("Begehen oder Begehenlassen einer Körperverletzung") (h.bh340 s340_bh),
   b "stgb-340-pun" s340_pun (t "Körperverletzung im Amt" threeMonthsToFive) (h.abs1_340 s340_pun),
   b "stgb-340-minor" s340_minor (t "Minder schwerer Fall" fiveYearsOrFine) (h.minor340 s340_minor),
   b "stgb-340-att" s340_att ("Der Versuch ist strafbar") (h.attemptOf (h.subj340 s340_att) s340_att),
   b "stgb-340-ext" s340_ext ("Die §§ 224 bis 229 gelten entsprechend") (h.ext340 s340_ext),
   b "stgb-343-subj" s343_subj ("Amtsträger, der zur Mitwirkung an einem der genannten Verfahren berufen ist") (h.subj343 s343_subj),
   b "stgb-343-n1" s343_n1 ("Strafverfahren oder Verfahren zur Anordnung einer behördlichen Verwahrung") (h.n1_343 s343_n1),
   b "stgb-343-n2" s343_n2 ("Bußgeldverfahren") (h.n2_343 s343_n2),
   b "stgb-343-n3" s343_n3 ("Disziplinar-, ehrengerichtliches oder berufsgerichtliches Verfahren") (h.n3_343 s343_n3),
   b "stgb-343-means" s343_means ("Körperliche Misshandlung, Gewalt, Gewaltandrohung oder seelische Qual") (h.means343 s343_means),
   b "stgb-343-purpose" s343_purpose ("Zweck, eine Aussage oder Erklärung oder deren Unterlassen zu erzwingen") (h.purpose343 s343_purpose),
   b "stgb-343-pun" s343_pun (t "Aussageerpressung" oneToTen) (h.abs1_343 s343_pun),
   b "stgb-343-minor" s343_minor (t "Minder schwerer Fall" sixMonthsToFive) (h.minor343 s343_minor),
   b "stgb-344-1a" s344_1a ("Amtsträger im Strafverfahren") (h.crim344 s344_1a),
   b "stgb-344-1b" s344_1b ("Absichtliche oder wissentliche Verfolgung eines Unschuldigen oder Nichtverfolgbaren") (h.act1_344 s344_1b),
   b "stgb-344-1p" s344_1p (t "Verfolgung Unschuldiger" oneToTen) (h.abs1_344 s344_1p),
   b "stgb-344-1m" s344_1m (t "Minder schwerer Fall" threeMonthsToFive) (h.minor344 s344_1m),
   b "stgb-344-1s2" s344_1s2 (t "Verfolgung Unschuldiger im Verwahrungsverfahren" oneToTen) (h.abs1s2_344 s344_1s2),
   b "stgb-344-2a" s344_2a ("Amtsträger im Verfahren zur Anordnung einer nicht freiheitsentziehenden Maßnahme") (h.measure344 s344_2a),
   b "stgb-344-2b" s344_2b ("Absichtliche oder wissentliche Verfolgung eines Nichtverfolgbaren") (h.act2_344 s344_2b),
   b "stgb-344-2p" s344_2p (t "Verfolgung im Maßnahmeverfahren" threeMonthsToFive) (h.abs2_344 s344_2p),
   b "stgb-344-2s2" s344_2s2 ("Satz 1 gilt sinngemäß für Bußgeld- und Disziplinarverfahren") (h.subj344b s344_2s2),
   b "stgb-344-2n1" s344_2n1 (t "Verfolgung im Bußgeldverfahren" threeMonthsToFive) (h.n1_344 s344_2n1),
   b "stgb-344-2n2" s344_2n2 (t "Verfolgung im Disziplinarverfahren" threeMonthsToFive) (h.n2_344 s344_2n2),
   b "stgb-344-2att" s344_2att ("Der Versuch ist strafbar") (h.attemptOf (h.subj344b s344_2att) s344_2att),
   b "stgb-345-1a" s345_1a ("Amtsträger bei der Vollstreckung einer freiheitsentziehenden Sanktion") (h.depriv345 s345_1a),
   b "stgb-345-1b" s345_1b ("Vollstreckung trotz gesetzlichen Vollstreckungsverbots") (h.exec345 s345_1b),
   b "stgb-345-1p" s345_1p (t "Vollstreckung gegen Unschuldige" oneToTen) (h.abs1_345 s345_1p),
   b "stgb-345-1m" s345_1m (t "Minder schwerer Fall" threeMonthsToFive) (h.minor345 s345_1m),
   b "stgb-345-2" s345_2 (t "Leichtfertige Vollstreckung" oneYearOrFine) (h.abs2_345 s345_2),
   b "stgb-345-3a" s345_3a ("Amtsträger bei der Vollstreckung einer Strafe oder Maßnahme, abgesehen von Absatz 1") (h.other345 s345_3a),
   b "stgb-345-3b" s345_3b ("Vollstreckung einer Strafe oder Maßnahme trotz Vollstreckungsverbots") (h.abs3s1_345 s345_3b),
   b "stgb-345-3p" s345_3p (t "Vollstreckung einer Strafe oder Maßnahme" threeMonthsToFive) (h.abs3s1_345 s345_3p),
   b "stgb-345-3s2" s345_3s2 (t "Vollstreckung sonstiger Rechtsfolgen" threeMonthsToFive) (h.abs3s2_345 s345_3s2),
   b "stgb-345-3n1" s345_3n1 ("Mitwirkung bei der Vollstreckung eines Jugendarrestes") (h.n1_345 s345_3n1),
   b "stgb-345-3n2" s345_3n2 ("Mitwirkung bei der Vollstreckung einer Geldbuße oder Nebenfolge") (h.n2_345 s345_3n2),
   b "stgb-345-3n3" s345_3n3 ("Mitwirkung bei der Vollstreckung eines Ordnungsgeldes oder einer Ordnungshaft") (h.n3_345 s345_3n3),
   b "stgb-345-3n4" s345_3n4 ("Mitwirkung bei der Vollstreckung einer Disziplinarmaßnahme") (h.n4_345 s345_3n4),
   b "stgb-345-3t" s345_3t ("Vollstreckung trotz Vollstreckungsverbots") (h.exec345 s345_3t),
   b "stgb-345-3att" s345_3att ("Der Versuch ist strafbar") (h.attemptOf (h.subj345c s345_3att) s345_3att),
   b "stgb-348-subj" s348_subj ("Zur Aufnahme öffentlicher Urkunden befugter Amtsträger innerhalb seiner Zuständigkeit") (h.subj348 s348_subj),
   b "stgb-348-cert" s348_cert ("Falsche Beurkundung einer rechtlich erheblichen Tatsache") (h.cert348 s348_cert),
   b "stgb-348-entry" s348_entry ("Falsche Eintragung oder Eingabe in öffentliche Register, Bücher oder Dateien") (h.entry348 s348_entry),
   b "stgb-348-pun" s348_pun (t "Falschbeurkundung im Amt" fiveYearsOrFine) (h.abs1_348 s348_pun),
   b "stgb-348-att" s348_att ("Der Versuch ist strafbar") (h.attemptOf (h.subj348 s348_att) s348_att),
   b "stgb-352-subj" s352_subj ("Gebührenerhebungsberechtigter Amtsträger, Anwalt oder Rechtsbeistand") (h.subj352 s352_subj),
   b "stgb-352-act" s352_act ("Erhebung nicht oder nicht in dieser Höhe geschuldeter Gebühren wider besseres Wissen") (h.act352 s352_act),
   b "stgb-352-pun" s352_pun (t "Gebührenüberhebung" oneYearOrFine) (h.abs1_352 s352_pun),
   b "stgb-352-att" s352_att ("Der Versuch ist strafbar") (h.attemptOf (h.subj352 s352_att) s352_att),
   b "stgb-353-subj" s353_subj ("Amtsträger, der Abgaben für eine öffentliche Kasse zu erheben hat") (h.subj353 s353_subj),
   b "stgb-353-collect" s353_collect ("Erhebung nicht oder nicht in dieser Höhe geschuldeter Abgaben wider besseres Wissen") (h.collect353 s353_collect),
   b "stgb-353-retain" s353_retain ("Das rechtswidrig Erhobene wird nicht zur Kasse gebracht") (h.retain353 s353_retain),
   b "stgb-353-pun" s353_pun (t "Abgabenüberhebung" threeMonthsToFive) (h.abs1_353 s353_pun),
   b "stgb-353-2" s353_2 (t "Leistungskürzung" threeMonthsToFive) (h.abs2_353 s353_2),
   b "stgb-353a-subj" s353a_subj ("Vertretung der Bundesrepublik gegenüber fremder Regierung, Staatengemeinschaft oder zwischenstaatlicher Einrichtung") (h.rep353a s353a_subj),
   b "stgb-353a-instr" s353a_instr ("Zuwiderhandeln gegen eine amtliche Anweisung") (h.violate353a s353a_instr),
   b "stgb-353a-report" s353a_report ("Unwahre Berichte tatsächlicher Art in Irreführungsabsicht") (h.report353a s353a_report),
   b "stgb-353a-pun" s353a_pun (t "Vertrauensbruch im auswärtigen Dienst" fiveYearsOrFine) (h.abs1_353a s353a_pun),
   b "stgb-353a-auth" s353a_auth ("Die Tat wird nur mit Ermächtigung der Bundesregierung verfolgt") (h.prosecutable353a s353a_auth)]

namespace Examples

def base : Act := { actor := "Anna Meier" }
/-- Bediensteter eines ausländischen Staates, künftige Diensthandlung, Tat nach § 334. -/
def foreign1 : Act := { base with futureAct := .yes, tgt1 := .yes, foreignCourt := .no, foreignServant := .yes, foreignCommissioned := .no, intlServant := .no, intlCommissioned := .no, foreignSoldier := .no, intlSoldier := .no }
def icc : Act := { base with futureAct := .yes, tgt2 := .yes, iccMember := .yes, iccServant := .no }
def nato : Act := { base with futureAct := .yes, tgt3 := .yes, natoSoldier := .yes, natoInland := .yes, natoServant := .no, natoEmployed := .no, natoPledged := .no }
def omission : Act := { base with inScope := .yes, performs := .no, omits := .yes }
def arb : Act := { base with arbitrator := .yes, fee := .yes, takesBehind := .yes, givesBehind := .no }
def bend : Act := { base with intent := .yes, judge := .yes, official := .no, arbitrator := .no, leadsCase := .yes, partyEffect := .yes, bendsLaw := .yes }
def harm : Act := { base with intent := .yes, official := .yes, inService := .yes, relatedToService := .no, bodilyHarm := .yes, commitsBH := .yes, letsBH := .no, bh224 := .no, minor := .no, aims := .yes, begun := .yes, completed := .yes }
def coerce : Act := { base with intent := .yes, official := .yes, partCrim := .yes, partFine := .no, partDisc := .no, mistreats := .yes, violence := .no, threatens := .no, tortures := .no, coercePurpose := .yes, minor := .no }
def persecute : Act := { base with intent := .yes, official := .yes, partCrimProc := .yes, partCustody := .no, partMeasure := .no, partFine := .no, partDisc := .no, purposely := .yes, knowingly := .no, innocent := .yes, immune := .no, prosecutes := .yes, worksToward := .no, minor := .no, aims := .yes, begun := .yes, completed := .yes }
def enforce : Act := { base with intent := .yes, official := .yes, partExecDepriv := .yes, partExecOther := .no, partYA := .no, partFineEnf := .no, partOrderEnf := .no, partDiscEnf := .no, executes := .yes, notAllowed := .yes, reckless := .no, minor := .no, coveredAbs1 := .no, aims := .yes, begun := .yes, completed := .yes }
def register : Act := { base with intent := .yes, official := .yes, authorised := .yes, competent := .yes, legalFact := .yes, falselyCertifies := .yes, falselyEntersRecord := .no, aims := .yes, begun := .yes, completed := .yes }
def overcharge : Act := { base with intent := .yes, official := .yes, lawyer := .no, legalCounsel := .no, mustCollectOwn := .yes, collects := .yes, knowsNotOwed := .yes, aims := .yes, begun := .yes, completed := .yes }
def levy : Act := { base with intent := .yes, official := .yes, mustLevy := .yes, collects := .yes, knowsNotOwed := .yes, notRemitted := .yes, payout := .no, deducts := .no, billsComplete := .no }
def diplomat : Act := { base with intent := .yes, represents := .yes, violates := .yes, falseReport := .no, misleadIntent := .no, authorisation := .yes }

def att340 (h : Act) : Guard := h.attemptOf (h.subj340 s340_att) s340_att
def att344 (h : Act) : Guard := h.attemptOf (h.subj344b s344_2att) s344_2att
def att345 (h : Act) : Guard := h.attemptOf (h.subj345c s345_3att) s345_3att
def att348 (h : Act) : Guard := h.attemptOf (h.subj348 s348_att) s348_att
def att352 (h : Act) : Guard := h.attemptOf (h.subj352 s352_att) s352_att

theorem foreign_and_international_persons_are_equated_only_for_a_future_act_and_the_named_offences :
    (foreign1.official1 s335a_1n2).established ∧
    (foreign1.n2a_335a s335a_1n2a).established ∧
    (foreign1.base1 s335a_1).established ∧
    (({ foreign1 with futureAct := .no } : Act).official1 s335a_1n2).established == false ∧
    (({ foreign1 with futureAct := .unknown } : Act).official1 s335a_1n2).established == false ∧
    (({ foreign1 with tgt1 := .no } : Act).official1 s335a_1n2).established == false ∧
    (({ foreign1 with foreignServant := .no } : Act).n2a_335a s335a_1n2a).established == false ∧
    (({ foreign1 with foreignServant := .no, foreignCommissioned := .yes } : Act).n2a_335a s335a_1n2a).established ∧
    (foreign1.judge1 s335a_1n1).established == false ∧
    (({ foreign1 with foreignCourt := .yes } : Act).judge1 s335a_1n1).established ∧
    (({ foreign1 with foreignServant := .no, intlServant := .yes } : Act).n2b_335a s335a_1n2b).established ∧
    (({ foreign1 with foreignServant := .no, intlSoldier := .yes } : Act).n2c_335a s335a_1n2c).established ∧
    (({ foreign1 with foreignServant := .no, intlSoldier := .yes } : Act).n2a_335a s335a_1n2a).established == false ∧
    (icc.judge2 s335a_2n1).established ∧
    (icc.official2 s335a_2n2).established == false ∧
    (({ icc with iccMember := .no, iccServant := .yes } : Act).official2 s335a_2n2).established ∧
    (({ icc with tgt2 := .no } : Act).judge2 s335a_2n1).established == false ∧
    (nato.soldier3 s335a_3n1).established ∧
    (({ nato with natoInland := .no } : Act).soldier3 s335a_3n1).established == false ∧
    (({ nato with natoSoldier := .no, natoServant := .yes } : Act).official3 s335a_3n2).established ∧
    (({ nato with natoEmployed := .yes, natoPledged := .yes } : Act).obliged3 s335a_3n3).established ∧
    (({ nato with natoEmployed := .yes, natoPledged := .no } : Act).obliged3 s335a_3n3).established == false ∧
    (({ nato with tgt3 := .no, natoEmployed := .yes, natoPledged := .yes } : Act).obliged3 s335a_3n3).established == false := by
  decide +kernel

theorem omission_equals_performance_within_the_bribery_provisions_and_arbitrator_fees_need_the_hidden_side :
    (omission.equated336 s336_omit).established ∧
    (omission.omit336 s336_omit).established ∧
    (omission.perform336 s336_perform).established == false ∧
    (({ omission with performs := .yes, omits := .no } : Act).perform336 s336_perform).established ∧
    (({ omission with omits := .no } : Act).equated336 s336_omit).established == false ∧
    (({ omission with inScope := .no } : Act).equated336 s336_omit).established == false ∧
    (({ omission with omits := .unknown } : Act).equated336 s336_omit).established == false ∧
    (arb.benefit337 s337_a).established ∧
    (arb.takes337 s337_take).established ∧
    (arb.gives337 s337_give).established == false ∧
    (({ arb with takesBehind := .no, givesBehind := .yes } : Act).gives337 s337_give).established ∧
    (({ arb with takesBehind := .no } : Act).benefit337 s337_a).established == false ∧
    (({ arb with takesBehind := .disputed } : Act).benefit337 s337_a).established == false ∧
    (({ arb with arbitrator := .no } : Act).benefit337 s337_a).established == false ∧
    (({ arb with fee := .no } : Act).benefit337 s337_a).established == false := by
  decide +kernel

theorem rechtsbeugung_needs_the_status_the_case_role_the_party_effect_and_the_bending_and_assault_in_office_needs_the_service_link :
    (bend.abs1_339 s339_pun).established ∧
    (({ bend with bendsLaw := .no } : Act).abs1_339 s339_pun).established == false ∧
    (({ bend with leadsCase := .no } : Act).abs1_339 s339_pun).established == false ∧
    (({ bend with partyEffect := .no } : Act).abs1_339 s339_pun).established == false ∧
    (({ bend with intent := .no } : Act).abs1_339 s339_pun).established == false ∧
    (({ bend with judge := .no } : Act).who339 s339_who).established == false ∧
    (({ bend with judge := .no, official := .yes } : Act).abs1_339 s339_pun).established ∧
    (({ bend with judge := .no, arbitrator := .yes } : Act).abs1_339 s339_pun).established ∧
    (({ bend with bendsLaw := .unknown } : Act).abs1_339 s339_pun).established == false ∧
    (harm.abs1_340 s340_pun).established ∧
    (harm.subj340 s340_subj).established ∧
    (({ harm with official := .no } : Act).abs1_340 s340_pun).established == false ∧
    (({ harm with inService := .no } : Act).abs1_340 s340_pun).established == false ∧
    (({ harm with inService := .no, relatedToService := .yes } : Act).abs1_340 s340_pun).established ∧
    (({ harm with bodilyHarm := .no } : Act).abs1_340 s340_pun).established == false ∧
    (({ harm with commitsBH := .no } : Act).bh340 s340_bh).established == false ∧
    (({ harm with commitsBH := .no, letsBH := .yes } : Act).bh340 s340_bh).established ∧
    (({ harm with intent := .no } : Act).abs1_340 s340_pun).established == false ∧
    (({ harm with minor := .yes } : Act).minor340 s340_minor).established ∧
    (harm.minor340 s340_minor).established == false ∧
    (({ harm with bh224 := .yes } : Act).ext340 s340_ext).established ∧
    (harm.ext340 s340_ext).established == false ∧
    (att340 { harm with completed := .no }).established ∧
    (att340 harm).established == false ∧
    (att340 { harm with completed := .unknown }).established == false ∧
    oneToFive.valid ∧ threeMonthsToFive.valid ∧ fiveYearsOrFine.valid := by
  decide +kernel

theorem coercion_of_statements_and_persecution_of_the_innocent_need_the_proceeding_the_means_and_the_intent :
    (coerce.abs1_343 s343_pun).established ∧
    (coerce.n1_343 s343_n1).established ∧
    (({ coerce with partCrim := .no, partFine := .yes } : Act).n2_343 s343_n2).established ∧
    (({ coerce with partCrim := .no, partDisc := .yes } : Act).n3_343 s343_n3).established ∧
    (({ coerce with partCrim := .no } : Act).abs1_343 s343_pun).established == false ∧
    (({ coerce with official := .no } : Act).abs1_343 s343_pun).established == false ∧
    (({ coerce with mistreats := .no } : Act).means343 s343_means).established == false ∧
    (({ coerce with mistreats := .no, threatens := .yes } : Act).abs1_343 s343_pun).established ∧
    (({ coerce with coercePurpose := .no } : Act).abs1_343 s343_pun).established == false ∧
    (({ coerce with intent := .no } : Act).abs1_343 s343_pun).established == false ∧
    (({ coerce with minor := .yes } : Act).minor343 s343_minor).established ∧
    (coerce.minor343 s343_minor).established == false ∧
    (persecute.abs1_344 s344_1p).established ∧
    (({ persecute with minor := .yes } : Act).minor344 s344_1m).established ∧
    (persecute.minor344 s344_1m).established == false ∧
    (({ persecute with partCrimProc := .no } : Act).abs1_344 s344_1p).established == false ∧
    (({ persecute with partCrimProc := .no, partCustody := .yes } : Act).abs1s2_344 s344_1s2).established ∧
    (({ persecute with purposely := .no } : Act).abs1_344 s344_1p).established == false ∧
    (({ persecute with purposely := .no, knowingly := .yes } : Act).abs1_344 s344_1p).established ∧
    (({ persecute with innocent := .no } : Act).abs1_344 s344_1p).established == false ∧
    (({ persecute with innocent := .no, immune := .yes } : Act).abs1_344 s344_1p).established ∧
    (({ persecute with prosecutes := .no } : Act).abs1_344 s344_1p).established == false ∧
    (({ persecute with prosecutes := .no, worksToward := .yes } : Act).abs1_344 s344_1p).established ∧
    (({ persecute with partCrimProc := .no, partMeasure := .yes, innocent := .no, immune := .yes } : Act).abs2_344 s344_2p).established ∧
    (({ persecute with partCrimProc := .no, partMeasure := .yes } : Act).abs2_344 s344_2p).established == false ∧
    (({ persecute with partCrimProc := .no, partFine := .yes, innocent := .no, immune := .yes } : Act).n1_344 s344_2n1).established ∧
    (({ persecute with partCrimProc := .no, partDisc := .yes, innocent := .no, immune := .yes } : Act).n2_344 s344_2n2).established ∧
    (att344 { persecute with partCrimProc := .no, partMeasure := .yes, completed := .no }).established ∧
    (att344 { persecute with partCrimProc := .no, partMeasure := .yes }).established == false ∧
    oneToTen.valid ∧ sixMonthsToFive.valid := by
  decide +kernel

theorem enforcement_against_the_innocent_needs_the_competence_the_prohibition_and_distinguishes_intent_from_recklessness :
    (enforce.abs1_345 s345_1p).established ∧
    (enforce.exec345 s345_3t).established ∧
    (({ enforce with notAllowed := .no } : Act).abs1_345 s345_1p).established == false ∧
    (({ enforce with executes := .no } : Act).abs1_345 s345_1p).established == false ∧
    (({ enforce with partExecDepriv := .no } : Act).abs1_345 s345_1p).established == false ∧
    (({ enforce with official := .no } : Act).abs1_345 s345_1p).established == false ∧
    (({ enforce with minor := .yes } : Act).minor345 s345_1m).established ∧
    (enforce.minor345 s345_1m).established == false ∧
    (enforce.abs2_345 s345_2).established == false ∧
    (({ enforce with intent := .no, reckless := .yes } : Act).abs2_345 s345_2).established ∧
    (({ enforce with intent := .no, reckless := .yes } : Act).abs1_345 s345_1p).established == false ∧
    (({ enforce with intent := .no, reckless := .no } : Act).abs2_345 s345_2).established == false ∧
    (({ enforce with intent := .unknown, reckless := .yes } : Act).abs2_345 s345_2).established == false ∧
    (({ enforce with partExecDepriv := .no, partExecOther := .yes } : Act).abs3s1_345 s345_3p).established ∧
    (({ enforce with partExecDepriv := .no, partExecOther := .yes, coveredAbs1 := .yes } : Act).abs3s1_345 s345_3p).established == false ∧
    (({ enforce with partExecDepriv := .no, partExecOther := .yes, coveredAbs1 := .unknown } : Act).abs3s1_345 s345_3p).established == false ∧
    (({ enforce with partExecDepriv := .no, partYA := .yes } : Act).abs3s2_345 s345_3s2).established ∧
    (({ enforce with partExecDepriv := .no, partYA := .yes } : Act).n1_345 s345_3n1).established ∧
    (({ enforce with partExecDepriv := .no, partFineEnf := .yes } : Act).n2_345 s345_3n2).established ∧
    (({ enforce with partExecDepriv := .no, partOrderEnf := .yes } : Act).n3_345 s345_3n3).established ∧
    (({ enforce with partExecDepriv := .no, partDiscEnf := .yes } : Act).n4_345 s345_3n4).established ∧
    (({ enforce with partExecDepriv := .no, partYA := .yes, notAllowed := .no } : Act).abs3s2_345 s345_3s2).established == false ∧
    (({ enforce with partExecDepriv := .no } : Act).abs3s2_345 s345_3s2).established == false ∧
    (att345 { enforce with partExecDepriv := .no, partExecOther := .yes, completed := .no }).established ∧
    (att345 { enforce with partExecDepriv := .no, partExecOther := .yes }).established == false ∧
    oneToTen.valid ∧ threeMonthsToFive.valid ∧ oneYearOrFine.valid := by
  decide +kernel

theorem falsification_in_office_overcharging_and_diplomatic_breach_need_their_status_and_act :
    (register.abs1_348 s348_pun).established ∧
    (register.cert348 s348_cert).established ∧
    (({ register with falselyCertifies := .no, falselyEntersRecord := .yes } : Act).entry348 s348_entry).established ∧
    (({ register with falselyCertifies := .no } : Act).abs1_348 s348_pun).established == false ∧
    (({ register with competent := .no } : Act).abs1_348 s348_pun).established == false ∧
    (({ register with authorised := .no } : Act).abs1_348 s348_pun).established == false ∧
    (({ register with legalFact := .no } : Act).abs1_348 s348_pun).established == false ∧
    (({ register with official := .no } : Act).abs1_348 s348_pun).established == false ∧
    (att348 { register with completed := .no }).established ∧
    (att348 register).established == false ∧
    (overcharge.abs1_352 s352_pun).established ∧
    (({ overcharge with official := .no, lawyer := .yes } : Act).abs1_352 s352_pun).established ∧
    (({ overcharge with official := .no, legalCounsel := .yes } : Act).subj352 s352_subj).established ∧
    (({ overcharge with official := .no } : Act).abs1_352 s352_pun).established == false ∧
    (({ overcharge with knowsNotOwed := .no } : Act).abs1_352 s352_pun).established == false ∧
    (({ overcharge with knowsNotOwed := .unknown } : Act).act352 s352_act).established == false ∧
    (({ overcharge with mustCollectOwn := .no } : Act).abs1_352 s352_pun).established == false ∧
    (({ overcharge with collects := .no } : Act).abs1_352 s352_pun).established == false ∧
    (att352 { overcharge with completed := .no }).established ∧
    (levy.abs1_353 s353_pun).established ∧
    (levy.subj353 s353_subj).established ∧
    (({ levy with notRemitted := .no } : Act).abs1_353 s353_pun).established == false ∧
    (({ levy with knowsNotOwed := .no } : Act).collect353 s353_collect).established == false ∧
    (({ levy with mustLevy := .no } : Act).abs1_353 s353_pun).established == false ∧
    (({ levy with payout := .yes, deducts := .yes, billsComplete := .yes } : Act).abs2_353 s353_2).established ∧
    (({ levy with payout := .yes, deducts := .yes, billsComplete := .no } : Act).abs2_353 s353_2).established == false ∧
    (({ levy with payout := .yes, deducts := .no, billsComplete := .yes } : Act).abs2_353 s353_2).established == false ∧
    (diplomat.abs1_353a s353a_pun).established ∧
    (diplomat.prosecutable353a s353a_auth).established ∧
    (({ diplomat with authorisation := .no } : Act).prosecutable353a s353a_auth).established == false ∧
    (({ diplomat with authorisation := .unknown } : Act).prosecutable353a s353a_auth).established == false ∧
    (({ diplomat with authorisation := .no } : Act).abs1_353a s353a_pun).established ∧
    (({ diplomat with violates := .no } : Act).abs1_353a s353a_pun).established == false ∧
    (({ diplomat with violates := .no, falseReport := .yes, misleadIntent := .yes } : Act).report353a s353a_report).established ∧
    (({ diplomat with violates := .no, falseReport := .yes, misleadIntent := .no } : Act).abs1_353a s353a_pun).established == false ∧
    (({ diplomat with represents := .no } : Act).abs1_353a s353a_pun).established == false ∧
    fiveYearsOrFine.valid ∧ oneYearOrFine.valid ∧ threeMonthsToFive.valid := by
  decide +kernel

private def demo (id description : String) (h : Act) : PackageCase :=
  ⟨"stgb-" ++ id, description, h.findings, none, [],
    ["Vorsatz, Amtsträger-, Richter- und Schiedsrichtereigenschaft, die Verfahrens- und Vollstreckungszuständigkeit, Handlungsformen, Vorteil, Unrechtsvereinbarung, Rechtsbeugung, Körperverletzung, Gesamtwürdigung und minder schwerer Fall sind festgestellt."]⟩

def cases : List PackageCase := [
  demo "335a-foreign-servant" "Ein Bediensteter eines ausländischen Staates wird für eine künftige Diensthandlung bestochen." foreign1,
  demo "335a-foreign-commissioned" "Eine mit öffentlichen Aufgaben für einen ausländischen Staat beauftragte Person." { foreign1 with foreignServant := .no, foreignCommissioned := .yes },
  demo "335a-foreign-court" "Ein Mitglied eines ausländischen Gerichts wird für eine künftige richterliche Handlung bestochen." { foreign1 with foreignServant := .no, foreignCourt := .yes },
  demo "335a-intl-organisation" "Ein Bediensteter einer internationalen Organisation." { foreign1 with foreignServant := .no, intlServant := .yes },
  demo "335a-soldier" "Ein Soldat eines ausländischen Staates." { foreign1 with foreignServant := .no, foreignSoldier := .yes },
  demo "335a-not-future" "Die Tat bezieht sich nicht auf eine künftige Handlung." { foreign1 with futureAct := .no },
  demo "335a-other-offence" "Die Tat ist keine der in Absatz 1 genannten Taten." { foreign1 with tgt1 := .no },
  demo "335a-icc-member" "Ein Mitglied des Internationalen Strafgerichtshofes, Tat nach § 331 Abs. 1 oder § 333 Abs. 1." icc,
  demo "335a-icc-servant" "Ein Bediensteter des Internationalen Strafgerichtshofes." { icc with iccMember := .no, iccServant := .yes },
  demo "335a-icc-wrong-offence" "Die Tat ist keine Tat nach § 331 Abs. 1 oder 3 oder § 333 Abs. 1 oder 3." { icc with tgt2 := .no },
  demo "335a-nato-soldier" "Ein Soldat der im Inland stationierten Truppen eines NATO-Vertragsstaates." nato,
  demo "335a-nato-servant" "Ein Bediensteter dieser Truppen." { nato with natoSoldier := .no, natoServant := .yes },
  demo "335a-nato-obliged" "Eine bei den Truppen beschäftigte und förmlich verpflichtete Person." { nato with natoEmployed := .yes, natoPledged := .yes },
  demo "335a-nato-not-pledged" "Die bei den Truppen beschäftigte Person ist nicht förmlich verpflichtet." { nato with natoEmployed := .yes, natoPledged := .no },
  demo "336-omit" "Der Amtsträger unterlässt die Diensthandlung." omission,
  demo "336-perform" "Der Amtsträger nimmt die Diensthandlung vor." { omission with performs := .yes, omits := .no },
  demo "336-out-of-scope" "Die Handlung liegt außerhalb der §§ 331 bis 335a." { omission with inScope := .no },
  demo "336-neither" "Weder Vornahme noch Unterlassen." { omission with omits := .no },
  demo "337-taking" "Der Schiedsrichter nimmt die Vergütung von einer Partei hinter dem Rücken der anderen an." arb,
  demo "337-giving" "Eine Partei gewährt dem Schiedsrichter die Vergütung hinter dem Rücken der anderen." { arb with takesBehind := .no, givesBehind := .yes },
  demo "337-open-fee" "Die Vergütung wird offen und von beiden Parteien gezahlt." { arb with takesBehind := .no },
  demo "337-not-arbitrator" "Der Empfänger ist kein Schiedsrichter." { arb with arbitrator := .no },
  demo "337-no-fee" "Es handelt sich nicht um eine Vergütung des Schiedsrichters." { arb with fee := .no },
  demo "339-judge" "Ein Richter beugt bei der Entscheidung das Recht zugunsten einer Partei." bend,
  demo "339-official" "Ein anderer Amtsträger beugt das Recht bei der Leitung einer Rechtssache." { bend with judge := .no, official := .yes },
  demo "339-arbitrator" "Ein Schiedsrichter beugt das Recht." { bend with judge := .no, arbitrator := .yes },
  demo "339-lawful" "Die Entscheidung ist vertretbar, das Recht wird nicht gebeugt." { bend with bendsLaw := .no },
  demo "339-no-case-role" "Der Täter leitet oder entscheidet keine Rechtssache." { bend with leadsCase := .no },
  demo "339-no-intent" "Dem Richter fehlt der Vorsatz." { bend with intent := .no },
  demo "339-no-status" "Der Täter ist weder Richter noch Amtsträger noch Schiedsrichter." { bend with judge := .no },
  demo "340-commits" "Ein Polizeibeamter verletzt im Dienst eine Person körperlich." harm,
  demo "340-lets" "Ein Vorgesetzter lässt eine Körperverletzung im Zusammenhang mit seinem Dienst begehen." { harm with inService := .no, relatedToService := .yes, commitsBH := .no, letsBH := .yes },
  demo "340-minor" "Minder schwerer Fall." { harm with minor := .yes },
  demo "340-extended" "Die Körperverletzung ist zugleich eine gefährliche Körperverletzung nach § 224." { harm with bh224 := .yes },
  demo "340-attempt" "Der Amtsträger setzt zur Körperverletzung an, sie wird nicht vollendet." { harm with bodilyHarm := .no, commitsBH := .no, completed := .no },
  demo "340-private" "Die Tat hat keinen Bezug zum Dienst." { harm with inService := .no },
  demo "340-no-harm" "Es liegt keine Körperverletzung vor." { harm with bodilyHarm := .no },
  demo "343-criminal" "Ein Amtsträger misshandelt im Strafverfahren einen Beschuldigten, um eine Aussage zu erzwingen." coerce,
  demo "343-fine-proceeding" "Der Amtsträger wirkt an einem Bußgeldverfahren mit." { coerce with partCrim := .no, partFine := .yes },
  demo "343-disciplinary" "Der Amtsträger wirkt an einem Disziplinarverfahren mit." { coerce with partCrim := .no, partDisc := .yes },
  demo "343-threat" "Der Amtsträger droht Gewalt an." { coerce with mistreats := .no, threatens := .yes },
  demo "343-no-purpose" "Es fehlt die Nötigungsabsicht." { coerce with coercePurpose := .no },
  demo "343-minor" "Minder schwerer Fall." { coerce with minor := .yes },
  demo "343-not-involved" "Der Amtsträger ist an keinem der Verfahren beteiligt." { coerce with partCrim := .no },
  demo "344-innocent" "Ein Staatsanwalt verfolgt wissentlich einen Unschuldigen." persecute,
  demo "344-minor" "Minder schwerer Fall." { persecute with minor := .yes },
  demo "344-custody" "Der Amtsträger wirkt an einem Verwahrungsverfahren mit." { persecute with partCrimProc := .no, partCustody := .yes },
  demo "344-measure" "Verfolgung in einem Verfahren zur Anordnung einer nicht freiheitsentziehenden Maßnahme." { persecute with partCrimProc := .no, partMeasure := .yes, innocent := .no, immune := .yes },
  demo "344-fine" "Verfolgung in einem Bußgeldverfahren." { persecute with partCrimProc := .no, partFine := .yes, innocent := .no, immune := .yes },
  demo "344-disciplinary" "Verfolgung in einem Disziplinarverfahren." { persecute with partCrimProc := .no, partDisc := .yes, innocent := .no, immune := .yes },
  demo "344-works-toward" "Der Amtsträger wirkt auf die Verfolgung hin." { persecute with prosecutes := .no, worksToward := .yes },
  demo "344-negligent" "Der Amtsträger handelt weder absichtlich noch wissentlich." { persecute with purposely := .no },
  demo "344-guilty" "Die verfolgte Person ist schuldig und verfolgbar." { persecute with innocent := .no, immune := .no },
  demo "344-attempt" "Der Amtsträger setzt zur Verfolgung an, sie unterbleibt." { persecute with partCrimProc := .no, partMeasure := .yes, completed := .no },
  demo "345-prison" "Ein Vollzugsbeamter vollstreckt eine Freiheitsstrafe, die nicht vollstreckt werden darf." enforce,
  demo "345-minor" "Minder schwerer Fall." { enforce with minor := .yes },
  demo "345-reckless" "Der Amtsträger vollstreckt leichtfertig." { enforce with intent := .no, reckless := .yes },
  demo "345-other-sanction" "Vollstreckung einer sonstigen Strafe oder Maßnahme." { enforce with partExecDepriv := .no, partExecOther := .yes },
  demo "345-youth-arrest" "Vollstreckung eines Jugendarrestes." { enforce with partExecDepriv := .no, partYA := .yes },
  demo "345-fine" "Vollstreckung einer Geldbuße." { enforce with partExecDepriv := .no, partFineEnf := .yes },
  demo "345-order" "Vollstreckung einer Ordnungshaft." { enforce with partExecDepriv := .no, partOrderEnf := .yes },
  demo "345-disciplinary" "Vollstreckung einer Disziplinarmaßnahme." { enforce with partExecDepriv := .no, partDiscEnf := .yes },
  demo "345-lawful" "Die Rechtsfolge durfte vollstreckt werden." { enforce with notAllowed := .no },
  demo "345-covered" "Der Fall ist von Absatz 1 erfasst." { enforce with partExecDepriv := .no, partExecOther := .yes, coveredAbs1 := .yes },
  demo "345-attempt" "Der Amtsträger setzt zur Vollstreckung an." { enforce with partExecDepriv := .no, partExecOther := .yes, executes := .no, completed := .no },
  demo "348-certify" "Ein Standesbeamter beurkundet eine rechtlich erhebliche Tatsache falsch." register,
  demo "348-entry" "Der Beamte trägt falsch in ein öffentliches Register ein." { register with falselyCertifies := .no, falselyEntersRecord := .yes },
  demo "348-no-competence" "Der Beamte ist nicht zuständig." { register with competent := .no },
  demo "348-not-authorised" "Der Beamte ist nicht zur Aufnahme öffentlicher Urkunden befugt." { register with authorised := .no },
  demo "348-no-legal-fact" "Die Tatsache ist rechtlich nicht erheblich." { register with legalFact := .no },
  demo "348-attempt" "Der Beamte setzt zur falschen Beurkundung an." { register with falselyCertifies := .no, completed := .no },
  demo "352-official" "Ein Amtsträger erhebt Gebühren, die der Zahlende nicht schuldet." overcharge,
  demo "352-lawyer" "Ein Anwalt erhebt Gebühren, die nicht geschuldet sind." { overcharge with official := .no, lawyer := .yes },
  demo "352-counsel" "Ein sonstiger Rechtsbeistand erhebt Gebühren, die nicht geschuldet sind." { overcharge with official := .no, legalCounsel := .yes },
  demo "352-no-knowledge" "Der Täter weiß nicht, dass die Gebühr nicht geschuldet ist." { overcharge with knowsNotOwed := .no },
  demo "352-not-entitled" "Die Gebühren sind nicht zu seinem Vorteil zu erheben." { overcharge with mustCollectOwn := .no },
  demo "352-attempt" "Der Amtsträger setzt zur Erhebung an." { overcharge with collects := .no, completed := .no },
  demo "353-pocketed" "Ein Amtsträger erhebt nicht geschuldete Abgaben und führt sie nicht ab." levy,
  demo "353-remitted" "Das Erhobene wird vollständig zur Kasse gebracht." { levy with notRemitted := .no },
  demo "353-no-knowledge" "Der Amtsträger weiß nicht, dass die Abgabe nicht geschuldet ist." { levy with knowsNotOwed := .no },
  demo "353-deduction" "Der Amtsträger kürzt eine Auszahlung rechtswidrig und rechnet sie als vollständig ab." { levy with mustLevy := .no, notRemitted := .no, payout := .yes, deducts := .yes, billsComplete := .yes },
  demo "353-deduction-open" "Die gekürzte Auszahlung wird offen als gekürzt abgerechnet." { levy with mustLevy := .no, notRemitted := .no, payout := .yes, deducts := .yes, billsComplete := .no },
  demo "353a-instruction" "Ein Diplomat missachtet bei Verhandlungen eine amtliche Anweisung, die Bundesregierung ermächtigt zur Verfolgung." diplomat,
  demo "353a-report" "Ein Diplomat erstattet unwahre Berichte, um die Bundesregierung irrezuleiten." { diplomat with violates := .no, falseReport := .yes, misleadIntent := .yes },
  demo "353a-no-mislead-intent" "Der unwahre Bericht erfolgt ohne Irreführungsabsicht." { diplomat with violates := .no, falseReport := .yes, misleadIntent := .no },
  demo "353a-private" "Der Täter vertritt die Bundesrepublik nicht." { diplomat with represents := .no },
  demo "353a-no-authorisation" "Die Bundesregierung hat nicht ermächtigt." { diplomat with authorisation := .no },
  demo "353a-open-authorisation" "Ob die Bundesregierung ermächtigt hat, ist offen." { diplomat with authorisation := .unknown }
]

end Examples

def package : Package := ⟨"office-offences",
  "Gleichstellung ausländischer Bediensteter, Unterlassen der Diensthandlung, Schiedsrichtervergütung, Rechtsbeugung, Körperverletzung im Amt, Aussageerpressung, Verfolgung und Vollstreckung gegen Unschuldige, Falschbeurkundung im Amt, Gebühren- und Abgabenüberhebung und Vertrauensbruch im auswärtigen Dienst nach §§ 335a bis 353a StGB",
  Examples.cases⟩


end GermanLegalLean.StGB.OfficeOffences
