import GermanLegalLean.Statutes.StGB.Mitigation

namespace GermanLegalLean.StGB.InsuranceAndCreditFraud

open BGB (Branch Package PackageCase)
open Mitigation (Range)

abbrev insuranceSource := "stgb.265.1.1.insurance-abuse"
abbrev attemptSource := "stgb.265.2.1.attempt"
abbrev creditSource := "stgb.265b.1.1.credit-application"
abbrev documentsSource := "stgb.265b.1.1.1.a.false-documents"
abbrev writtenSource := "stgb.265b.1.1.1.b.false-written-statements"
abbrev advantageSource := "stgb.265b.1.1.1.advantage-and-relevance"
abbrev omissionSource := "stgb.265b.1.1.2.unreported-deterioration"
abbrev preventedSource := "stgb.265b.2.1.prevented-performance"
abbrev effortSource := "stgb.265b.2.2.serious-effort"
abbrev businessSource := "stgb.265b.3.1.1.business-definition"
abbrev loanSource := "stgb.265b.3.1.2.credit-definition"

/-- § 265 und § 265b Abs. 1: Freiheitsstrafe bis zu drei Jahren oder Geldstrafe. -/
def range : Range := { maxMonths := 36, fineMaxRates := some 360 }

structure Claim where
  actor : String
  intent : Evidence := .yes
  /-- Die Sache ist gegen Untergang, Beschädigung, Brauchbarkeitsverlust, Verlust oder Diebstahl versichert. -/
  insured : Evidence := .yes
  /-- Beschädigen, Zerstören, Brauchbarkeit beeinträchtigen, Beiseiteschaffen oder Überlassen ist vollendet. -/
  completed : Evidence := .yes
  /-- Unmittelbares Ansetzen ohne Vollendung der Handlung. -/
  attempted : Evidence := .no
  /-- Absicht, sich oder einem Dritten Leistungen aus der Versicherung zu verschaffen. -/
  purpose : Evidence := .yes
  /-- Die Tat ist nach § 263 mit Strafe bedroht. -/
  fraudPunishable : Evidence := .no
  deriving Repr

def Claim.core (c : Claim) (act : Evidence) (src : String) : Guard := .all [
  .fact "Vorsatz" c.intent [src],
  .fact "Die Sache ist gegen Untergang, Beschädigung, Verlust oder Diebstahl versichert" c.insured [src],
  .fact "Handlung" act [src],
  .fact "Absicht, Leistungen aus der Versicherung zu erlangen" c.purpose [src],
  .deny (.fact "Die Tat ist in § 263 mit Strafe bedroht" c.fraudPunishable [src])]

def Claim.abs1 (c : Claim) : Guard := c.core c.completed insuranceSource
def Claim.abs2 (c : Claim) : Guard := c.core c.attempted attemptSource

def Claim.findings (c : Claim) : List (Branch String) :=
  [⟨"stgb-265-1-insurance", [insuranceSource], c.actor,
     s!"Versicherungsmissbrauch: {range.text}", c.abs1, none⟩,
   ⟨"stgb-265-2-attempt", [attemptSource, insuranceSource], c.actor,
     "Der Versuch des Versicherungsmissbrauchs ist strafbar", c.abs2, none⟩]

structure Loan where
  actor : String
  intent : Evidence := .yes
  /-- Antrag auf Gewährung, Belassung oder Veränderung der Bedingungen eines Kredits. -/
  application : Evidence := .yes
  /-- Der Kredit ist für einen Betrieb oder ein Unternehmen (auch vorgetäuscht) bestimmt. -/
  forBusiness : Evidence := .yes
  /-- Der Kreditgeber ist ein Betrieb oder Unternehmen mit kaufmännisch eingerichtetem Geschäftsbetrieb. -/
  lenderBusiness : Evidence := .yes
  /-- Gelddarlehen, Akzeptkredit, Stundung, Diskontierung, Bürgschaft oder ähnlich (Abs. 3 Nr. 2). -/
  creditKind : Evidence := .yes
  falseDocuments : Evidence := .no
  falseWritten : Evidence := .no
  unreportedWorsening : Evidence := .no
  advantageous : Evidence := .yes
  relevant : Evidence := .yes
  /-- Der Täter verhindert freiwillig, dass der Kreditgeber die Leistung erbringt. -/
  prevented : Evidence := .no
  /-- Die Leistung unterbleibt ohne Zutun des Täters. -/
  notPaidAnyway : Evidence := .no
  /-- Der Täter bemüht sich freiwillig und ernsthaft, das Erbringen zu verhindern. -/
  seriousEffort : Evidence := .no
  deriving Repr

def Loan.frame (l : Loan) : Guard := .all [
  .fact "Vorsatz" l.intent [creditSource],
  .fact "Antrag auf Gewährung, Belassung oder Veränderung eines Kredits" l.application [creditSource],
  .fact "Der Kredit ist für einen Betrieb oder ein Unternehmen bestimmt" l.forBusiness [creditSource, businessSource],
  .fact "Der Kreditgeber ist ein Betrieb oder Unternehmen mit kaufmännischem Geschäftsbetrieb" l.lenderBusiness [creditSource, businessSource],
  .fact "Der Antrag betrifft einen Kredit im Sinne des Abs. 3 Nr. 2" l.creditKind [creditSource, loanSource]]

def Loan.advantage (l : Loan) : Guard := .all [
  .fact "Die Angaben sind für den Kreditnehmer vorteilhaft" l.advantageous [advantageSource],
  .fact "Die Angaben sind für die Entscheidung über den Antrag erheblich" l.relevant [advantageSource]]

def Loan.documents (l : Loan) : Guard := .all [
  l.frame,
  .fact "Unrichtige oder unvollständige Unterlagen über wirtschaftliche Verhältnisse werden vorgelegt" l.falseDocuments [documentsSource],
  l.advantage]

def Loan.written (l : Loan) : Guard := .all [
  l.frame,
  .fact "Schriftlich unrichtige oder unvollständige Angaben über wirtschaftliche Verhältnisse" l.falseWritten [writtenSource],
  l.advantage]

def Loan.omission (l : Loan) : Guard := .all [
  l.frame,
  .fact "Verschlechterungen der dargestellten wirtschaftlichen Verhältnisse werden nicht mitgeteilt" l.unreportedWorsening [omissionSource],
  .fact "Die Verschlechterungen sind für die Entscheidung erheblich" l.relevant [omissionSource]]

def Loan.offence (l : Loan) : Guard := .any [l.documents, l.written, l.omission]

def Loan.repentance (l : Loan) : Guard := .all [
  l.offence, .fact "Der Täter verhindert freiwillig die Leistung des Kreditgebers" l.prevented [preventedSource]]

def Loan.repentanceTry (l : Loan) : Guard := .all [
  l.offence,
  .fact "Die Leistung unterbleibt ohne Zutun des Täters" l.notPaidAnyway [effortSource],
  .fact "Der Täter bemüht sich freiwillig und ernsthaft, die Leistung zu verhindern" l.seriousEffort [effortSource]]

def Loan.findings (l : Loan) : List (Branch String) :=
  [⟨"stgb-265b-1-documents", [creditSource, documentsSource, advantageSource, businessSource, loanSource], l.actor,
     s!"Kreditbetrug durch unrichtige Unterlagen: {range.text}", l.documents, none⟩,
   ⟨"stgb-265b-1-written", [creditSource, writtenSource, advantageSource, businessSource, loanSource], l.actor,
     s!"Kreditbetrug durch unrichtige schriftliche Angaben: {range.text}", l.written, none⟩,
   ⟨"stgb-265b-1-omission", [creditSource, omissionSource, businessSource, loanSource], l.actor,
     s!"Kreditbetrug durch Verschweigen von Verschlechterungen: {range.text}", l.omission, none⟩,
   ⟨"stgb-265b-2-prevented", [preventedSource], l.actor,
     "Straflosigkeit wegen tätiger Reue: Der Täter verhindert die Leistung", l.repentance, none⟩,
   ⟨"stgb-265b-2-effort", [effortSource], l.actor,
     "Straflosigkeit wegen tätiger Reue: ernsthaftes Bemühen bei unterbliebener Leistung", l.repentanceTry, none⟩]

namespace Examples

def burner : Claim := { actor := "Karl Berg" }
def borrower : Loan := { actor := "Lena Roth", falseDocuments := .yes }

theorem insurance_needs_insured_thing_and_purpose :
    burner.abs1.established ∧
    ({ burner with insured := .no } : Claim).abs1.established false ∧
    ({ burner with purpose := .no } : Claim).abs1.established false ∧
    ({ burner with completed := .no } : Claim).abs1.established false := by decide

theorem fraud_displaces_insurance_abuse :
    ({ burner with fraudPunishable := .yes } : Claim).abs1.established false ∧
    ({ burner with fraudPunishable := .yes, completed := .no, attempted := .yes } : Claim).abs2.established false ∧
    ({ burner with fraudPunishable := .no } : Claim).abs1.established := by decide

theorem attempt_needs_no_completed_act :
    ({ burner with completed := .no, attempted := .yes } : Claim).abs2.established ∧
    ({ burner with completed := .no, attempted := .yes } : Claim).abs1.established false ∧
    burner.abs2.established false := by decide

theorem credit_fraud_needs_business_credit_and_advantage :
    borrower.documents.established ∧
    ({ borrower with forBusiness := .no } : Loan).documents.established false ∧
    ({ borrower with lenderBusiness := .no } : Loan).documents.established false ∧
    ({ borrower with creditKind := .no } : Loan).documents.established false ∧
    ({ borrower with advantageous := .no } : Loan).documents.established false := by decide

theorem written_form_and_omission_differ :
    ({ borrower with falseDocuments := .no, falseWritten := .yes } : Loan).written.established ∧
    ({ borrower with falseDocuments := .no } : Loan).written.established false ∧
    ({ borrower with falseDocuments := .no, unreportedWorsening := .yes, advantageous := .no } : Loan).omission.established ∧
    ({ borrower with falseDocuments := .no, unreportedWorsening := .yes, relevant := .no } : Loan).omission.established false := by decide

theorem repentance_needs_the_offence :
    ({ borrower with prevented := .yes } : Loan).repentance.established ∧
    ({ borrower with prevented := .yes, falseDocuments := .no } : Loan).repentance.established false ∧
    ({ borrower with notPaidAnyway := .yes, seriousEffort := .yes } : Loan).repentanceTry.established ∧
    ({ borrower with notPaidAnyway := .yes } : Loan).repentanceTry.established false ∧
    borrower.repentance.established false := by decide

private def claimCase (id description : String) (c : Claim) : PackageCase :=
  ⟨"stgb-" ++ id, description, c.findings, none, [],
    ["Vorsatz, Versicherung der Sache, Handlung, Absicht der Leistungserlangung und die Strafbarkeit nach § 263 sind festgestellt."]⟩

private def loanCase (id description : String) (l : Loan) : PackageCase :=
  ⟨"stgb-" ++ id, description, l.findings, none, [],
    ["Vorsatz, Antrag, Betriebs- und Kreditbegriff, Unrichtigkeit der Angaben, Vorteil, Erheblichkeit und tätige Reue sind festgestellt."]⟩

def cases : List PackageCase := [
  claimCase "265-arson-insured-car" "Der Täter zündet sein vollkaskoversichertes Auto an, um die Versicherungssumme zu erhalten." burner,
  claimCase "265-not-insured" "Der Täter zerstört seine Vase, die nicht versichert ist, und meldet nichts."
    { burner with insured := .no },
  claimCase "265-no-purpose" "Der Täter beschädigt versehentlich seine versicherte Kamera und meldet den Schaden erst danach."
    { burner with purpose := .no },
  claimCase "265-fraud-also-punishable" "Der Täter lässt sein versichertes Auto beiseiteschaffen und täuscht die Versicherung über den Diebstahl; die Versicherung zahlt irrtumsbedingt."
    { burner with fraudPunishable := .yes },
  claimCase "265-attempt" "Der Täter schüttet Benzin über sein versichertes Haus und wird beim Anzünden gestört."
    { burner with completed := .no, attempted := .yes },
  loanCase "265b-false-balance-sheet" "Der Geschäftsführer legt der Bank eine geschönte Bilanz für einen Betriebsmittelkredit vor." borrower,
  loanCase "265b-false-written-statement" "Der Inhaber macht in einem Kreditantrag für seine GmbH schriftlich falsche Angaben zu den Umsätzen."
    { borrower with falseDocuments := .no, falseWritten := .yes },
  loanCase "265b-oral-only" "Der Inhaber beschönigt nur mündlich die Auftragslage; Unterlagen und schriftliche Angaben sind richtig."
    { borrower with falseDocuments := .no },
  loanCase "265b-concealed-worsening" "Der Geschäftsführer verschweigt bei Vorlage der Bilanz einen inzwischen eingetretenen Großverlust."
    { borrower with falseDocuments := .no, unreportedWorsening := .yes },
  loanCase "265b-private-loan" "Der Täter beantragt ein Privatdarlehen für ein Auto und beschönigt sein Einkommen."
    { borrower with forBusiness := .no },
  loanCase "265b-no-advantage" "Die unrichtige Bilanz verschlechtert die Aussichten des Antragstellers und ist nicht vorteilhaft."
    { borrower with advantageous := .no },
  loanCase "265b-repentance-prevented" "Der Täter widerruft den Antrag und verhindert so die Auszahlung des Kredits freiwillig."
    { borrower with prevented := .yes },
  loanCase "265b-repentance-effort" "Die Bank zahlt aus eigenem Grund nicht aus; der Täter hatte sich zuvor freiwillig und ernsthaft um die Rücknahme bemüht."
    { borrower with notPaidAnyway := .yes, seriousEffort := .yes },
  loanCase "265b-no-repentance" "Der Täter bereut innerlich, tut aber nichts und die Bank zahlt aus." borrower
]

end Examples

def package : Package := ⟨"insurance-and-credit-fraud","Versicherungsmissbrauch und Kreditbetrug nach §§ 265, 265b StGB",Examples.cases⟩

end GermanLegalLean.StGB.InsuranceAndCreditFraud
