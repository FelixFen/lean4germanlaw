import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.GewSchG.DwellingClaim

open BGB (Branch Package PackageCase)

abbrev householdAtActSource := "gewschg.2.1.common-durable-household-at-act"
abbrev injuryDemandSource := "gewschg.2.1.demand-exclusive-use"
abbrev householdAtThreatSource := "gewschg.2.6.threat-common-durable-household"
abbrev threatDemandSource := "gewschg.2.6.demand-exclusive-use-to-avoid-hardship"
abbrev childHardshipSource := "gewschg.2.6.child-welfare-can-be-hardship"
abbrev correspondingSource := "gewschg.2.6.paragraphs-2-to-5-correspondingly"

structure Facts where
  injured : String
  perpetrator : String
  actUnder1Abs1Or3 : Evidence := .unknown
  threatUnder1Abs2No1Or3 : Evidence := .unknown
  commonDurableHousehold : Evidence := .unknown
  hardshipAvoidanceRequired : Evidence := .unknown
  childWelfareImpaired : Evidence := .unknown
  paragraphs2to5Applied : Evidence := .unknown
  deriving Repr

def Facts.partiesNamed (f : Facts) : Guard := .all [
  .check "Die verletzte oder bedrohte Person ist bezeichnet" !f.injured.isEmpty,
  .check "Der Täter ist bezeichnet" !f.perpetrator.isEmpty]

/-- § 2 Abs. 1: Tat nach § 1 Abs. 1 Satz 1, auch in Verbindung mit Abs. 3,
    und auf Dauer angelegter gemeinsamer Haushalt zum Tatzeitpunkt. -/
def Facts.injuryDwelling (f : Facts) : Guard := .all [
  f.partiesNamed,
  .fact "Es liegt eine Tat nach § 1 Abs. 1 Satz 1, auch in Verbindung mit Abs. 3, vor"
    f.actUnder1Abs1Or3 [householdAtActSource],
  .fact "Die verletzte Person führte zum Zeitpunkt der Tat mit dem Täter einen auf Dauer angelegten gemeinsamen Haushalt"
    f.commonDurableHousehold [householdAtActSource]]

/-- § 2 Abs. 6 Satz 1: Drohung nach § 1 Abs. 2 Satz 1 Nr. 1, auch in Verbindung
    mit Abs. 3, gemeinsamer Haushalt und Erforderlichkeit zur Vermeidung
    einer unbilligen Härte. -/
def Facts.threatDwellingHardship (f : Facts) : Guard := .all [
  f.partiesNamed,
  .fact "Es liegt eine Drohung nach § 1 Abs. 2 Satz 1 Nr. 1, auch in Verbindung mit Abs. 3, vor"
    f.threatUnder1Abs2No1Or3 [householdAtThreatSource],
  .fact "Die bedrohte Person führte zum Zeitpunkt der Drohung einen auf Dauer angelegten gemeinsamen Haushalt mit dem Täter"
    f.commonDurableHousehold [householdAtThreatSource],
  .fact "Die Überlassung ist erforderlich, um eine unbillige Härte zu vermeiden"
    f.hardshipAvoidanceRequired [threatDemandSource]]

/-- § 2 Abs. 6 Satz 2: Beeinträchtigung des Wohls von im Haushalt lebenden
    Kindern als Fall einer unbilligen Härte. -/
def Facts.childHardship (f : Facts) : Guard := .all [
  f.partiesNamed,
  .fact "Es liegt eine Drohung nach § 1 Abs. 2 Satz 1 Nr. 1, auch in Verbindung mit Abs. 3, vor"
    f.threatUnder1Abs2No1Or3 [householdAtThreatSource],
  .fact "Die bedrohte Person führte zum Zeitpunkt der Drohung einen auf Dauer angelegten gemeinsamen Haushalt mit dem Täter"
    f.commonDurableHousehold [householdAtThreatSource],
  .fact "Das Wohl von im Haushalt lebenden Kindern ist beeinträchtigt"
    f.childWelfareImpaired [childHardshipSource]]

/-- § 2 Abs. 6 Satz 3: Die Absätze 2 bis 5 gelten im Übrigen entsprechend.
    Inhaltliche Grenzen aus Abs. 2 bis 5 werden in diesem Paket nicht
    ausmodelliert (Paket dwelling-limits). -/
def Facts.correspondingLimits (f : Facts) : Guard := .all [
  f.partiesNamed,
  .fact "Es liegt eine Drohung nach § 1 Abs. 2 Satz 1 Nr. 1, auch in Verbindung mit Abs. 3, vor"
    f.threatUnder1Abs2No1Or3 [householdAtThreatSource],
  .fact "Die bedrohte Person führte zum Zeitpunkt der Drohung einen auf Dauer angelegten gemeinsamen Haushalt mit dem Täter"
    f.commonDurableHousehold [householdAtThreatSource],
  .fact "Die Absätze 2 bis 5 sind auf den Fall entsprechend anzuwenden"
    f.paragraphs2to5Applied [correspondingSource]]

def Facts.findings (f : Facts) : List (Branch String) :=
  [⟨"gewschg-2-injury-dwelling", [householdAtActSource, injuryDemandSource], f.injured,
     "Die verletzte Person kann die gemeinsam genutzte Wohnung zur alleinigen Benutzung verlangen.", f.injuryDwelling, none⟩,
   ⟨"gewschg-2-threat-dwelling-hardship", [householdAtThreatSource, threatDemandSource], f.injured,
     "Die bedrohte Person kann die Überlassung der gemeinsam genutzten Wohnung verlangen, wenn dies erforderlich ist, um eine unbillige Härte zu vermeiden.", f.threatDwellingHardship, none⟩,
   ⟨"gewschg-2-child-hardship", [householdAtThreatSource, childHardshipSource], f.injured,
     "Unbillige Härte kann auch wegen Beeinträchtigung des Kindeswohls gegeben sein.", f.childHardship, none⟩,
   ⟨"gewschg-2-corresponding-limits", [householdAtThreatSource, correspondingSource], f.injured,
     "Die Absätze 2 bis 5 gelten entsprechend.", f.correspondingLimits, none⟩]

namespace Examples

def base : Facts := ⟨"Lena Berger", "Mark Berger", .unknown, .unknown, .unknown, .unknown, .unknown, .unknown⟩

theorem injury_dwelling_requires_act_and_common_durable_household :
    ({ base with actUnder1Abs1Or3 := .yes, commonDurableHousehold := .yes } : Facts).injuryDwelling.established = true ∧
    ({ base with actUnder1Abs1Or3 := .yes, commonDurableHousehold := .no } : Facts).injuryDwelling.established = false ∧
    ({ base with actUnder1Abs1Or3 := .yes, commonDurableHousehold := .no } : Facts).injuryDwelling.established false = true ∧
    ({ base with injured := "", actUnder1Abs1Or3 := .yes, commonDurableHousehold := .yes } : Facts).injuryDwelling.established = false := by decide

theorem threat_dwelling_requires_hardship_avoidance :
    ({ base with threatUnder1Abs2No1Or3 := .yes, commonDurableHousehold := .yes, hardshipAvoidanceRequired := .yes } : Facts).threatDwellingHardship.established = true ∧
    ({ base with threatUnder1Abs2No1Or3 := .yes, commonDurableHousehold := .yes, hardshipAvoidanceRequired := .unknown } : Facts).threatDwellingHardship.established = false ∧
    ({ base with threatUnder1Abs2No1Or3 := .yes, commonDurableHousehold := .yes, hardshipAvoidanceRequired := .unknown } : Facts).threatDwellingHardship.established false = false ∧
    ({ base with threatUnder1Abs2No1Or3 := .no, commonDurableHousehold := .yes, hardshipAvoidanceRequired := .yes } : Facts).threatDwellingHardship.established = false ∧
    ({ base with threatUnder1Abs2No1Or3 := .no, commonDurableHousehold := .yes, hardshipAvoidanceRequired := .yes } : Facts).threatDwellingHardship.established false = true := by decide

theorem child_welfare_impairment_supports_hardship_branch :
    ({ base with threatUnder1Abs2No1Or3 := .yes, commonDurableHousehold := .yes, childWelfareImpaired := .yes } : Facts).childHardship.established = true ∧
    ({ base with threatUnder1Abs2No1Or3 := .yes, commonDurableHousehold := .yes, childWelfareImpaired := .yes } : Facts).threatDwellingHardship.established = false ∧
    ({ base with threatUnder1Abs2No1Or3 := .yes, commonDurableHousehold := .yes, childWelfareImpaired := .yes } : Facts).threatDwellingHardship.established false = false ∧
    ({ base with threatUnder1Abs2No1Or3 := .yes, commonDurableHousehold := .yes, childWelfareImpaired := .no } : Facts).childHardship.established = false ∧
    ({ base with threatUnder1Abs2No1Or3 := .yes, commonDurableHousehold := .yes, childWelfareImpaired := .no } : Facts).childHardship.established false = true := by decide

theorem paragraphs_2_to_5_correspondingly_apply_to_threat_dwelling :
    ({ base with threatUnder1Abs2No1Or3 := .yes, commonDurableHousehold := .yes, paragraphs2to5Applied := .yes } : Facts).correspondingLimits.established = true ∧
    ({ base with threatUnder1Abs2No1Or3 := .no, commonDurableHousehold := .yes, paragraphs2to5Applied := .yes } : Facts).correspondingLimits.established = false ∧
    ({ base with threatUnder1Abs2No1Or3 := .no, commonDurableHousehold := .yes, paragraphs2to5Applied := .yes } : Facts).correspondingLimits.established false = true ∧
    ({ base with threatUnder1Abs2No1Or3 := .yes, commonDurableHousehold := .yes, paragraphs2to5Applied := .unknown } : Facts).correspondingLimits.established = false := by decide

private def demo (id description : String) (f : Facts) : PackageCase :=
  ⟨"gewschg-2-" ++ id, description, f.findings, none, [],
    ["Tat oder Drohung, gemeinsamer Haushalt und weitere Umstände sind als Evidence festgestellt."]⟩

def cases : List PackageCase := [
  demo "injury-supported" "Tat nach § 1 Abs. 1 und auf Dauer angelegter gemeinsamer Haushalt sind festgestellt."
    { base with actUnder1Abs1Or3 := .yes, commonDurableHousehold := .yes },
  demo "injury-no-household" "Ein auf Dauer angelegter gemeinsamer Haushalt zum Tatzeitpunkt ist nicht festgestellt."
    { base with actUnder1Abs1Or3 := .yes, commonDurableHousehold := .no },
  demo "threat-supported" "Drohung nach § 1 Abs. 2 Satz 1 Nr. 1, gemeinsamer Haushalt und Erforderlichkeit zur Vermeidung einer unbilligen Härte sind festgestellt."
    { base with threatUnder1Abs2No1Or3 := .yes, commonDurableHousehold := .yes, hardshipAvoidanceRequired := .yes },
  demo "threat-hardship-open" "Die Erforderlichkeit zur Vermeidung einer unbilligen Härte ist nicht festgestellt."
    { base with threatUnder1Abs2No1Or3 := .yes, commonDurableHousehold := .yes, hardshipAvoidanceRequired := .unknown },
  demo "threat-refuted" "Eine Drohung nach § 1 Abs. 2 Satz 1 Nr. 1 ist nicht festgestellt."
    { base with threatUnder1Abs2No1Or3 := .no, commonDurableHousehold := .yes, hardshipAvoidanceRequired := .yes },
  demo "child-supported" "Das Wohl von im Haushalt lebenden Kindern ist beeinträchtigt; die allgemeine Härterfordernis ist nicht gesondert festgestellt."
    { base with threatUnder1Abs2No1Or3 := .yes, commonDurableHousehold := .yes, hardshipAvoidanceRequired := .unknown, childWelfareImpaired := .yes },
  demo "corresponding-supported" "Drohung und gemeinsamer Haushalt sind festgestellt; die Absätze 2 bis 5 sind entsprechend anzuwenden."
    { base with threatUnder1Abs2No1Or3 := .yes, commonDurableHousehold := .yes, hardshipAvoidanceRequired := .yes, paragraphs2to5Applied := .yes }
]

end Examples

def package : Package := ⟨"dwelling-claim", "Überlassung einer gemeinsam genutzten Wohnung nach § 2 GewSchG", Examples.cases⟩

end GermanLegalLean.GewSchG.DwellingClaim
