import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.ProdHaftG.DamagesScope

open BGB (Branch Package PackageCase)

abbrev contributorySource := "prodhaftg.6.1.contributory-fault-bgb254"
abbrev holderFaultSource := "prodhaftg.6.1.property-holder-fault-equated"
abbrev noReductionSource := "prodhaftg.6.2.no-reduction-third-party-cause"
abbrev allocationSource := "prodhaftg.6.2.internal-allocation-correspondingly"
abbrev deathSource := "prodhaftg.7.1.death-healing-and-assets-loss"
abbrev funeralSource := "prodhaftg.7.1.funeral-costs"
abbrev maintenanceSource := "prodhaftg.7.2.maintenance-loss-of-third-party"
abbrev unbornSource := "prodhaftg.7.2.unborn-third-party"
abbrev griefSource := "prodhaftg.7.3.close-person-grief-compensation"
abbrev presumptionSource := "prodhaftg.7.3.close-relative-presumption"
abbrev bodilySource := "prodhaftg.8.1.bodily-injury-healing-and-assets"
abbrev nonPecuniarySource := "prodhaftg.8.1.nonpecuniary-fair-compensation"
abbrev annuitySource := "prodhaftg.9.1.future-loss-as-money-annuity"
abbrev bgb843Source := "prodhaftg.9.2.bgb-843-correspondingly"
abbrev capSource := "prodhaftg.10.1.personal-injury-cap-85-million"
abbrev proportionalSource := "prodhaftg.10.2.proportional-reduction-above-cap"
abbrev selfRetentionSource := "prodhaftg.11.1.property-victim-bears-500-euro"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]

inductive Relationship where
  | spouse | lifePartner | parent | child | otherClose | none
  deriving Repr, DecidableEq

def presumedClose : Relationship → Bool
  | .spouse => true
  | .lifePartner => true
  | .parent => true
  | .child => true
  | .otherClose => false
  | .none => false

structure Facts where
  subject : String := "Geschädigte Person"
  victimFaultContributed : Evidence := .unknown
  propertyDamageCase : Evidence := .unknown
  holderFault : Evidence := .unknown
  defectAndThirdPartyCause : Evidence := .unknown
  internalAllocationSection5 : Evidence := .unknown
  deathHealingAndLoss : Evidence := .unknown
  funeralCostsBearer : Evidence := .unknown
  maintenanceLoss : Evidence := .unknown
  unbornThirdParty : Evidence := .unknown
  closeGrief : Evidence := .unknown
  relationship : Relationship := .none
  bodilyInjuryHealingAndLoss : Evidence := .unknown
  nonPecuniaryDamage : Evidence := .unknown
  futureLossForAnnuity : Evidence := .unknown
  sameProductPersonInjury : Evidence := .unknown
  personalInjuryTotalEUR : Nat := 0
  individualClaimEUR : Nat := 0
  propertyDamageOccurred : Evidence := .unknown
  propertyDamageEUR : Nat := 0
  deriving Repr

def capEUR : Nat := 85000000

def cappedTotal (total : Nat) : Nat := min total capEUR

def proportionalShare (total claim : Nat) : Nat :=
  if total == 0 then 0 else if total <= capEUR then claim else claim * capEUR / total

def selfBorneProperty (damage : Nat) : Nat := min damage 500

def recoverableProperty (damage : Nat) : Nat := damage - min damage 500

def contributoryRule (f : Facts) : Branch String :=
  ⟨"contributory-fault", [contributorySource], f.subject,
    "Mitverschulden des Geschädigten mindert nach § 254 BGB (Höhe als Prämisse festgestellt)",
    fact contributorySource "Bei der Entstehung des Schadens hat ein Verschulden des Geschädigten mitgewirkt" f.victimFaultContributed, none⟩

def holderFaultRule (f : Facts) : Branch String :=
  ⟨"holder-fault-property", [holderFaultSource, contributorySource], f.subject,
    "Bei Sachbeschädigung steht das Verschulden des Gewaltinhabers dem Verschulden des Geschädigten gleich (§ 6 Abs. 1 Satz 2 ProdHaftG)",
    .all [fact holderFaultSource "Es liegt ein Fall der Sachbeschädigung vor" f.propertyDamageCase,
      fact holderFaultSource "Das Verschulden des Inhabers der tatsächlichen Gewalt hat mitgewirkt" f.holderFault], none⟩

def noReductionRule (f : Facts) : Branch String :=
  ⟨"no-reduction-third-party", [noReductionSource, allocationSource], f.subject,
    "Keine Haftungsminderung bei Fehler- und Drittursache; § 5 Satz 2 gilt entsprechend (§ 6 Abs. 2 ProdHaftG)",
    .all [fact noReductionSource "Der Schaden wurde durch Fehler des Produkts und zugleich durch Handlung eines Dritten verursacht" f.defectAndThirdPartyCause,
      fact allocationSource "Die Innenzuordnung nach § 5 Satz 2 ist entsprechend heranzuziehen" f.internalAllocationSection5], none⟩

def deathRule (f : Facts) : Branch String :=
  ⟨"death-healing-loss", [deathSource], f.subject,
    "Bei Tötung: Heilungskosten und Vermögensnachteil während der Krankheit (§ 7 Abs. 1 Satz 1 ProdHaftG)",
    fact deathSource "Tötung mit versuchter Heilung, Erwerbs- oder Bedürfnisnachteil während der Krankheit" f.deathHealingAndLoss, none⟩

def funeralRule (f : Facts) : Branch String :=
  ⟨"funeral-costs", [funeralSource], f.subject,
    "Beerdigungskosten sind der kostenpflichtigen Person zu ersetzen (§ 7 Abs. 1 Satz 2 ProdHaftG)",
    fact funeralSource "Die Person hat die Beerdigungskosten zu tragen" f.funeralCostsBearer, none⟩

def maintenanceRule (f : Facts) : Branch String :=
  ⟨"maintenance-loss", [maintenanceSource], f.subject,
    "Unterhaltsschaden eines Dritten nach Tötung (§ 7 Abs. 2 Satz 1 ProdHaftG)",
    fact maintenanceSource "Der Getötete war kraft Gesetzes unterhaltspflichtig oder konnte es werden und dem Dritten ist der Unterhalt entzogen" f.maintenanceLoss, none⟩

def unbornRule (f : Facts) : Branch String :=
  ⟨"unborn-maintenance", [unbornSource, maintenanceSource], f.subject,
    "Unterhaltsersatz auch für zur Zeit der Verletzung gezeugten, noch nicht geborenen Dritten (§ 7 Abs. 2 Satz 2 ProdHaftG)",
    .all [fact maintenanceSource "Der Getötete war kraft Gesetzes unterhaltspflichtig oder konnte es werden und dem Dritten ist der Unterhalt entzogen" f.maintenanceLoss,
      fact unbornSource "Der Dritte war zur Zeit der Verletzung gezeugt, aber noch nicht geboren" f.unbornThirdParty], none⟩

def griefRule (f : Facts) : Branch String :=
  ⟨"grief-compensation", [griefSource], f.subject,
    "Angemessene Geldentschädigung für seelisches Leid eines Hinterbliebenen in besonderem Näheverhältnis (§ 7 Abs. 3 Satz 1 ProdHaftG)",
    fact griefSource "Der Hinterbliebene stand zur Zeit der Verletzung in besonderem persönlichen Näheverhältnis und erlitt seelisches Leid" f.closeGrief, none⟩

def presumptionRule (f : Facts) : Branch String :=
  ⟨"close-presumption", [presumptionSource], f.subject,
    "Besonderes persönliches Näheverhältnis wird vermutet (Ehegatte, Lebenspartner, Elternteil oder Kind) (§ 7 Abs. 3 Satz 2 ProdHaftG)",
    .check "Die Person ist Ehegatte, Lebenspartner, Elternteil oder Kind des Getöteten" (presumedClose f.relationship), none⟩

def bodilyInjuryRule (f : Facts) : Branch String :=
  ⟨"bodily-injury", [bodilySource], f.subject,
    "Bei Körper- oder Gesundheitsverletzung: Heilungskosten und Vermögensnachteil (§ 8 Satz 1 ProdHaftG)",
    fact bodilySource "Verletzung mit Heilungskosten und Erwerbs- oder Bedürfnisnachteil" f.bodilyInjuryHealingAndLoss, none⟩

def nonPecuniaryRule (f : Facts) : Branch String :=
  ⟨"nonpecuniary", [nonPecuniarySource, bodilySource], f.subject,
    "Billige Entschädigung in Geld für Schaden, der nicht Vermögensschaden ist (§ 8 Satz 2 ProdHaftG)",
    .all [fact bodilySource "Verletzung mit Heilungskosten und Erwerbs- oder Bedürfnisnachteil" f.bodilyInjuryHealingAndLoss,
      fact nonPecuniarySource "Es besteht ein Schaden, der nicht Vermögensschaden ist" f.nonPecuniaryDamage], none⟩

def annuityRule (f : Facts) : Branch String :=
  ⟨"money-annuity", [annuitySource], f.subject,
    "Zukünftiger Ersatz wegen Erwerbsminderung, vermehrter Bedürfnisse oder § 7-Abs.-2-Unterhalt durch Geldrente (§ 9 Abs. 1 ProdHaftG)",
    fact annuitySource "Der Schaden betrifft Erwerbsfähigkeit, vermehrte Bedürfnisse des Verletzten oder Unterhalt eines Dritten für die Zukunft" f.futureLossForAnnuity, none⟩

def capRule (f : Facts) : Branch String :=
  ⟨"liability-cap", [capSource, proportionalSource], f.subject,
    s!"Personenschäden haften nur bis {cappedTotal f.personalInjuryTotalEUR} EUR (Höchstbetrag 85 Mio. EUR, § 10 Abs. 1 ProdHaftG)",
    .all [fact capSource "Personenschäden wurden durch ein Produkt oder gleiche Produkte mit demselben Fehler verursacht" f.sameProductPersonInjury,
      .check "Der Gesamtbetrag ist positiv" (0 < f.personalInjuryTotalEUR)], none⟩

def proportionalRule (f : Facts) : Branch String :=
  ⟨"proportional-reduction", [proportionalSource, capSource], f.subject,
    s!"Einzelentschädigung verringert sich auf {proportionalShare f.personalInjuryTotalEUR f.individualClaimEUR} EUR (§ 10 Abs. 2 ProdHaftG)",
    .all [fact capSource "Personenschäden wurden durch ein Produkt oder gleiche Produkte mit demselben Fehler verursacht" f.sameProductPersonInjury,
      .check "Die Gesamtentschädigungen übersteigen den Höchstbetrag" (capEUR < f.personalInjuryTotalEUR)], none⟩

def selfRetentionRule (f : Facts) : Branch String :=
  ⟨"self-retention-500", [selfRetentionSource], f.subject,
    s!"Sachschaden: {selfBorneProperty f.propertyDamageEUR} EUR selbst zu tragen, {recoverableProperty f.propertyDamageEUR} EUR ersatzfähig (§ 11 ProdHaftG)",
    fact selfRetentionSource "Es liegt eine Sachbeschädigung vor" f.propertyDamageOccurred, none⟩

def branches (f : Facts) : List (Branch String) :=
  [contributoryRule f, holderFaultRule f, noReductionRule f, deathRule f, funeralRule f,
    maintenanceRule f, unbornRule f, griefRule f, presumptionRule f, bodilyInjuryRule f,
    nonPecuniaryRule f, annuityRule f, capRule f, proportionalRule f, selfRetentionRule f]

namespace Examples

def base : Facts := {
  victimFaultContributed := .no, propertyDamageCase := .no, holderFault := .no,
  defectAndThirdPartyCause := .no, internalAllocationSection5 := .no,
  deathHealingAndLoss := .no, funeralCostsBearer := .no, maintenanceLoss := .no,
  unbornThirdParty := .no, closeGrief := .no, relationship := .none,
  bodilyInjuryHealingAndLoss := .no, nonPecuniaryDamage := .no, futureLossForAnnuity := .no,
  sameProductPersonInjury := .no, personalInjuryTotalEUR := 0, individualClaimEUR := 0,
  propertyDamageOccurred := .no, propertyDamageEUR := 0 }

theorem contributory_and_holder_and_no_reduction :
    (contributoryRule { base with victimFaultContributed := .yes }).supported ∧
    (holderFaultRule { base with propertyDamageCase := .yes, holderFault := .yes }).supported ∧
    (noReductionRule { base with defectAndThirdPartyCause := .yes, internalAllocationSection5 := .yes }).supported ∧
    (contributoryRule base).supported = false := by decide

theorem death_scope_and_maintenance :
    (deathRule { base with deathHealingAndLoss := .yes }).supported ∧
    (funeralRule { base with funeralCostsBearer := .yes }).supported ∧
    (maintenanceRule { base with maintenanceLoss := .yes }).supported ∧
    (unbornRule { base with maintenanceLoss := .yes, unbornThirdParty := .yes }).supported ∧
    (griefRule { base with closeGrief := .yes }).supported ∧
    (presumptionRule { base with relationship := .spouse }).supported ∧
    (presumptionRule { base with relationship := .otherClose }).supported = false := by decide

theorem bodily_injury_annuity_and_nonpecuniary :
    (bodilyInjuryRule { base with bodilyInjuryHealingAndLoss := .yes }).supported ∧
    (nonPecuniaryRule { base with bodilyInjuryHealingAndLoss := .yes, nonPecuniaryDamage := .yes }).supported ∧
    (annuityRule { base with futureLossForAnnuity := .yes }).supported := by decide

theorem cap_and_proportional_reduction :
    cappedTotal 10000000 = 10000000 ∧ cappedTotal 170000000 = 85000000 ∧
    proportionalShare 10000000 4000000 = 4000000 ∧
    proportionalShare 170000000 85000000 = 42500000 ∧
    (capRule { base with sameProductPersonInjury := .yes, personalInjuryTotalEUR := 170000000, individualClaimEUR := 85000000 }).supported ∧
    (proportionalRule { base with sameProductPersonInjury := .yes, personalInjuryTotalEUR := 170000000, individualClaimEUR := 85000000 }).supported ∧
    (proportionalRule { base with sameProductPersonInjury := .yes, personalInjuryTotalEUR := 10000000 }).supported = false := by decide

theorem self_retention_500_euro :
    selfBorneProperty 400 = 400 ∧ recoverableProperty 400 = 0 ∧
    selfBorneProperty 500 = 500 ∧ recoverableProperty 500 = 0 ∧
    recoverableProperty 501 = 1 ∧ recoverableProperty 1500 = 1000 ∧
    (selfRetentionRule { base with propertyDamageOccurred := .yes, propertyDamageEUR := 1500 }).supported ∧
    (selfRetentionRule base).supported = false := by decide

private def demo (id description : String) (f : Facts) : PackageCase :=
  ⟨"prodhaftg-" ++ id, description, branches f, none, [], []⟩

def cases : List PackageCase := [
  demo "6-contributory-fault" "Ein Mitverschulden des Geschädigten hat mitgewirkt; die Quote ist festgestellt." { base with victimFaultContributed := .yes },
  demo "6-holder-fault-property" "Sachbeschädigung; das Verschulden des Gewaltinhabers hat mitgewirkt." { base with propertyDamageCase := .yes, holderFault := .yes },
  demo "6-third-party-no-reduction" "Fehler und Handlung eines Dritten verursachten den Schaden zugleich." { base with defectAndThirdPartyCause := .yes, internalAllocationSection5 := .yes },
  demo "7-death-scope" "Tötung mit Heilungsversuch, Beerdigungspflicht und nahestehendem Ehegatten." { base with deathHealingAndLoss := .yes, funeralCostsBearer := .yes, closeGrief := .yes, relationship := .spouse },
  demo "7-maintenance-unborn" "Unterhaltsrecht eines gezeugten, noch nicht geborenen Dritten ist entzogen." { base with maintenanceLoss := .yes, unbornThirdParty := .yes },
  demo "7-close-other-person" "Enge Person außerhalb der Vermutungskategorien mit seelischem Leid." { base with closeGrief := .yes, relationship := .otherClose },
  demo "8-9-bodily-annuity" "Körperverletzung mit immateriellem Schaden und zukünftigem Erwerbsausfall." { base with bodilyInjuryHealingAndLoss := .yes, nonPecuniaryDamage := .yes, futureLossForAnnuity := .yes },
  demo "10-cap-proportional" "Mehrere Personenschäden übersteigen insgesamt 85 Mio. EUR." { base with sameProductPersonInjury := .yes, personalInjuryTotalEUR := 170000000, individualClaimEUR := 85000000 },
  demo "10-cap-not-exceeded" "Die Personenschäden bleiben unter dem Höchstbetrag." { base with sameProductPersonInjury := .yes, personalInjuryTotalEUR := 10000000, individualClaimEUR := 4000000 },
  demo "11-property-1500" "Sachschaden von 1.500 EUR; 500 EUR sind selbst zu tragen." { base with propertyDamageOccurred := .yes, propertyDamageEUR := 1500 },
  demo "11-property-500-boundary" "Sachschaden von genau 500 EUR bleibt vollständig beim Geschädigten." { base with propertyDamageOccurred := .yes, propertyDamageEUR := 500 },
  demo "6-fault-open" "Ob ein Mitverschulden mitgewirkt hat, ist offen." { base with victimFaultContributed := .unknown }
]

end Examples

def package : Package :=
  ⟨"damages-scope", "Schadensumfang, Höchstbetrag und Selbstbehalt nach §§ 6–11 ProdHaftG", Examples.cases⟩

end GermanLegalLean.ProdHaftG.DamagesScope
