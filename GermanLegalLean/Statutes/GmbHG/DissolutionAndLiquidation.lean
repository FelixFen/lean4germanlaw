import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.GmbHG.DissolutionAndLiquidation

open BGB (Branch Package PackageCase)

abbrev expiryTimeSource := "gmbh.60.1.1.no1.expiry-of-contractual-time"
abbrev resolutionSource := "gmbh.60.1.1.no2.dissolution-resolution-three-quarters"
abbrev insolvencySource := "gmbh.60.1.1.no4.insolvency-opening-and-continuation"
abbrev deletionSource := "gmbh.60.1.1.no7.deletion-for-lack-of-assets"
abbrev courtGroundSource := "gmbh.61.1.1.court-dissolution-important-reasons"
abbrev courtTenthSource := "gmbh.61.2.2.tenth-share-for-dissolution-action"
abbrev seatCourtSource := "gmbh.61.3.1.landgericht-at-seat-exclusively-competent"
abbrev registerSource := "gmbh.65.1.1.register-dissolution"
abbrev announcementSource := "gmbh.65.2.1.announcement-in-gesellschaftsblaetter"
abbrev directorsLiquidationSource := "gmbh.66.1.1.liquidation-by-directors"
abbrev courtAppointmentSource := "gmbh.66.2.1.court-appointment-of-liquidators-on-tenth"
abbrev removalSource := "gmbh.66.3.2.removal-of-non-court-liquidators-by-resolution"
abbrev liquidatorTasksSource := "gmbh.70.1.liquidator-tasks"
abbrev proRataSource := "gmbh.72.1.pro-rata-asset-distribution"
abbrev sperrjahrSource := "gmbh.73.1.1.sperrjahr-before-distribution"
abbrev disputedSecuritySource := "gmbh.73.2.2.disputed-creditor-security"
abbrev closingSource := "gmbh.74.1.1.register-closing-of-liquidation"
abbrev booksSource := "gmbh.74.2.1.books-retained-ten-years"
abbrev nullityActionSource := "gmbh.75.1.1.nullity-action-for-contract-defects"
abbrev cureSource := "gmbh.76.1.cure-object-defect-by-unanimous-resolution"
abbrev contributionsSource := "gmbh.77.3.1.shareholder-contributions-for-obligations"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]

structure Facts where
  subject : String := "Muster-GmbH"
  contractualTimeExpired : Evidence := .unknown
  resolutionPassed : Evidence := .unknown
  contractOtherwiseResolution : Evidence := .unknown
  votesFor : Nat := 0
  votesCast : Nat := 0
  insolvencyOpened : Evidence := .unknown
  insolvencyEndsPreservingCompany : Evidence := .unknown
  continuationResolved : Evidence := .unknown
  deletionForLackAssets : Evidence := .unknown
  courtDissolutionGround : Evidence := .unknown
  dissolutionActionShare : Nat := 0
  liquidatorApplicationShare : Nat := 0
  capital : Nat := 25000
  actionDirectedAgainstCompany : Evidence := .unknown
  landgerichtAtSeatCompetent : Evidence := .unknown
  dissolutionOccurred : Evidence := .unknown
  registerExceptionApplies : Evidence := .unknown
  announcedInGesellschaftsblaetter : Evidence := .unknown
  creditorsInvited : Evidence := .unknown
  liquidationTransferredToOthers : Evidence := .unknown
  insolvencyLiquidationException : Evidence := .unknown
  courtAppointmentImportantReason : Evidence := .unknown
  nonCourtLiquidator : Evidence := .unknown
  removalResolutionPassed : Evidence := .unknown
  liquidatorTasksEstablished : Evidence := .unknown
  share : Nat := 0
  sumShares : Nat := 0
  distributableAmount : Nat := 0
  payoutAmount : Nat := 0
  assetDistributionUnderway : Evidence := .unknown
  monthsSinceCreditorInvitation : Nat := 0
  debtsDischargedOrSecured : Evidence := .unknown
  disputedOrNonExecutableObligation : Evidence := .unknown
  securityProvidedToCreditor : Evidence := .unknown
  liquidationEndedAndFinalAccount : Evidence := .unknown
  booksRetentionYears : Nat := 0
  booksGivenToShareholderOrThird : Evidence := .unknown
  contractLacksCapitalOrObject : Evidence := .unknown
  objectProvisionsVoid : Evidence := .unknown
  nullityClaimantAuthorized : Evidence := .unknown
  objectDefect : Evidence := .unknown
  unanimousResolution : Evidence := .unknown
  shareholderCount : Nat := 0
  registeredNullity : Evidence := .unknown
  promisedPaymentsRequired : Evidence := .unknown
  neededAmount : Nat := 0
  promisedTotal : Nat := 0
  deriving Repr

def expiryOfTimeRule (f : Facts) : Branch String :=
  ⟨"gmbh-60-expiry-of-time", [expiryTimeSource], f.subject,
    "Die Gesellschaft wird durch Ablauf der im Gesellschaftsvertrag bestimmten Zeit aufgelöst.",
    .all [.check "Die Gesellschaft ist bezeichnet" !f.subject.isEmpty,
      fact expiryTimeSource "Die im Gesellschaftsvertrag bestimmte Zeit ist abgelaufen" f.contractualTimeExpired], none⟩

def resolutionThreeQuartersRule (f : Facts) : Branch String :=
  ⟨"gmbh-60-resolution-three-quarters", [resolutionSource], f.subject,
    "Die Gesellschaft wird durch Beschluß der Gesellschafter aufgelöst; die erforderliche Mehrheit von drei Vierteilen der abgegebenen Stimmen ist erreicht und der Gesellschaftsvertrag bestimmt nichts anderes.",
    .all [.check "Die Stimmen für den Beschluß erreichen drei Viertel der abgegebenen Stimmen" (0 < f.votesCast && 3 * f.votesCast <= 4 * f.votesFor),
      fact resolutionSource "Der Beschluß der Gesellschafter über die Auflösung wurde gefaßt" f.resolutionPassed,
      .deny (fact resolutionSource "Der Gesellschaftsvertrag bestimmt für den Auflösungsbeschluß ein anderes" f.contractOtherwiseResolution)], none⟩

def resolutionContractOtherwiseRule (f : Facts) : Branch String :=
  ⟨"gmbh-60-resolution-contract-otherwise", [resolutionSource], f.subject,
    "Die Gesellschaft wird durch Beschluß der Gesellschafter aufgelöst, weil der Gesellschaftsvertrag für diesen Beschluß ein anderes bestimmt.",
    .all [fact resolutionSource "Der Beschluß der Gesellschafter über die Auflösung wurde gefaßt" f.resolutionPassed,
      fact resolutionSource "Der Gesellschaftsvertrag bestimmt für den Auflösungsbeschluß ein anderes" f.contractOtherwiseResolution], none⟩

def insolvencyOpeningRule (f : Facts) : Branch String :=
  ⟨"gmbh-60-insolvency-opening", [insolvencySource], f.subject,
    "Die Gesellschaft wird durch die Eröffnung des Insolvenzverfahrens aufgelöst.",
    .all [fact insolvencySource "Das Insolvenzverfahren über das Vermögen der Gesellschaft ist eröffnet" f.insolvencyOpened], none⟩

def insolvencyContinuationRule (f : Facts) : Branch String :=
  ⟨"gmbh-60-insolvency-continuation", [insolvencySource], f.subject,
    "Die Gesellschafter können die Fortsetzung der Gesellschaft beschließen, weil das Verfahren auf Antrag des Schuldners eingestellt oder nach Bestätigung eines Insolvenzplans, der den Fortbestand vorsieht, aufgehoben wurde.",
    .all [fact insolvencySource "Das Insolvenzverfahren über das Vermögen der Gesellschaft ist eröffnet" f.insolvencyOpened,
      fact insolvencySource "Das Verfahren wurde auf Antrag des Schuldners eingestellt oder nach Bestätigung eines Insolvenzplans, der den Fortbestand der Gesellschaft vorsieht, aufgehoben" f.insolvencyEndsPreservingCompany,
      fact insolvencySource "Die Gesellschafter haben die Fortsetzung der Gesellschaft beschlossen" f.continuationResolved], none⟩

def deletionForLackAssetsRule (f : Facts) : Branch String :=
  ⟨"gmbh-60-deletion-lack-assets", [deletionSource], f.subject,
    "Die Gesellschaft wird durch die Löschung wegen Vermögenslosigkeit nach § 394 FamFG aufgelöst.",
    .all [fact deletionSource "Die Gesellschaft ist wegen Vermögenslosigkeit nach § 394 FamFG gelöscht" f.deletionForLackAssets], none⟩

def courtDissolutionGroundRule (f : Facts) : Branch String :=
  ⟨"gmbh-61-court-ground", [courtGroundSource], f.subject,
    "Die Gesellschaft kann durch gerichtliches Urteil aufgelöst werden, weil die Erreichung des Gesellschaftszweckes unmöglich wird oder andere wichtige Gründe in den Verhältnissen der Gesellschaft vorliegen.",
    .all [fact courtGroundSource "Die Erreichung des Gesellschaftszweckes ist unmöglich oder andere in den Verhältnissen der Gesellschaft liegende wichtige Gründe für die Auflösung sind vorhanden" f.courtDissolutionGround], none⟩

def courtDissolutionStandingRule (f : Facts) : Branch String :=
  ⟨"gmbh-61-court-standing-tenth", [courtTenthSource], f.subject,
    "Die Auflösungsklage kann von den Gesellschaftern erhoben werden, deren Geschäftsanteile zusammen mindestens dem zehnten Teil des Stammkapitals entsprechen.",
    .all [.check "Das Stammkapital ist positiv" (0 < f.capital),
      .check "Die Anteile der klagenden Gesellschafter erreichen mindestens ein Zehntel des Stammkapitals" (f.capital <= 10 * f.dissolutionActionShare),
      fact courtTenthSource "Die Auflösungsklage ist gegen die Gesellschaft gerichtet" f.actionDirectedAgainstCompany], none⟩

def seatCourtRule (f : Facts) : Branch String :=
  ⟨"gmbh-61-seat-court", [seatCourtSource], f.subject,
    "Für die Klage ist das Landgericht ausschließlich zuständig, in dessen Bezirk die Gesellschaft ihren Sitz hat.",
    .all [fact seatCourtSource "Das angerufene Landgericht ist das Landgericht, in dessen Bezirk die Gesellschaft ihren Sitz hat, und es ist ausschließlich zuständig" f.landgerichtAtSeatCompetent], none⟩

def registerDissolutionRule (f : Facts) : Branch String :=
  ⟨"gmbh-65-register-dissolution", [registerSource], f.subject,
    "Die Auflösung der Gesellschaft ist zur Eintragung in das Handelsregister anzumelden.",
    .all [fact registerSource "Die Auflösung der Gesellschaft liegt vor" f.dissolutionOccurred,
      .deny (fact registerSource "Es liegt ein Fall der Eröffnung oder Ablehnung der Eröffnung des Insolvenzverfahrens oder der gerichtlichen Feststellung eines Mangels des Gesellschaftsvertrags vor" f.registerExceptionApplies)], none⟩

def announcementRule (f : Facts) : Branch String :=
  ⟨"gmbh-65-announcement", [announcementSource], f.subject,
    "Die Auflösung ist von den Liquidatoren in den Gesellschaftsblättern bekanntzumachen und die Gläubiger sind aufzufordern, sich zu melden.",
    .all [fact announcementSource "Die Auflösung wird von den Liquidatoren in den Gesellschaftsblättern bekanntgemacht" f.announcedInGesellschaftsblaetter,
      fact announcementSource "Die Gläubiger werden durch die Bekanntmachung aufgefordert, sich bei der Gesellschaft zu melden" f.creditorsInvited], none⟩

def directorsLiquidationRule (f : Facts) : Branch String :=
  ⟨"gmbh-66-directors-liquidate", [directorsLiquidationSource], f.subject,
    "Die Liquidation erfolgt durch die Geschäftsführer, weil kein Insolvenzfall vorliegt und die Liquidation nicht anderen Personen übertragen ist.",
    .all [fact directorsLiquidationSource "Die Auflösung liegt vor und kein Fall des Insolvenzverfahrens ist gegeben" f.dissolutionOccurred,
      .deny (fact directorsLiquidationSource "Die Liquidation ist durch den Gesellschaftsvertrag oder durch Beschluß der Gesellschafter anderen Personen übertragen" f.liquidationTransferredToOthers),
      .deny (fact directorsLiquidationSource "Es liegt ein Fall des Insolvenzverfahrens vor" f.insolvencyLiquidationException)], none⟩

def courtAppointmentRule (f : Facts) : Branch String :=
  ⟨"gmbh-66-court-appointment", [courtAppointmentSource], f.subject,
    "Auf Antrag von Gesellschaftern mit mindestens einem Zehntel des Stammkapitals kann aus wichtigen Gründen die Bestellung von Liquidatoren durch das Gericht erfolgen.",
    .all [.check "Das Stammkapital ist positiv" (0 < f.capital),
      .check "Die Anteile der Antragsteller erreichen mindestens ein Zehntel des Stammkapitals" (f.capital <= 10 * f.liquidatorApplicationShare),
      fact courtAppointmentSource "Wichtige Gründe für die Bestellung von Liquidatoren durch das Gericht sind vorhanden" f.courtAppointmentImportantReason], none⟩

def removalByResolutionRule (f : Facts) : Branch String :=
  ⟨"gmbh-66-removal-by-resolution", [removalSource], f.subject,
    "Liquidatoren, die nicht vom Gericht ernannt sind, können durch Beschluß der Gesellschafter vor Ablauf des Zeitraums abberufen werden, für den sie bestellt sind.",
    .all [fact removalSource "Der Liquidator ist nicht vom Gericht ernannt" f.nonCourtLiquidator,
      fact removalSource "Die Gesellschafter haben die Abberufung vor Ablauf des Bestellungszeitraums beschlossen" f.removalResolutionPassed], none⟩

def liquidatorTasksRule (f : Facts) : Branch String :=
  ⟨"gmbh-70-liquidator-tasks", [liquidatorTasksSource], f.subject,
    "Die Liquidatoren haben die laufenden Geschäfte zu beendigen, die Verpflichtungen zu erfüllen, die Forderungen einzuziehen, das Vermögen in Geld umzusetzen und die Gesellschaft gerichtlich und außergerichtlich zu vertreten.",
    .all [fact liquidatorTasksSource "Die Liquidatoren beendigen die laufenden Geschäfte, erfüllen die Verpflichtungen, ziehen die Forderungen ein, setzen das Vermögen in Geld um und vertreten die Gesellschaft gerichtlich und außergerichtlich" f.liquidatorTasksEstablished], none⟩

def proRataDistributionRule (f : Facts) : Branch String :=
  ⟨"gmbh-72-pro-rata-distribution", [proRataSource], f.subject,
    "Das Vermögen wird unter die Gesellschafter nach Verhältnis ihrer Geschäftsanteile verteilt.",
    .all [.check "Die Geschäftsanteile summieren sich positiv" (0 < f.sumShares),
      .check "Die Auszahlung entspricht dem Anteil an der verteilbaren Summe" (f.payoutAmount * f.sumShares == f.share * f.distributableAmount),
      fact proRataSource "Vermögen der Gesellschaft wird an die Gesellschafter verteilt" f.assetDistributionUnderway], none⟩

def sperrjahrDistributionRule (f : Facts) : Branch String :=
  ⟨"gmbh-73-sperrjahr", [sperrjahrSource], f.subject,
    "Die Verteilung darf vorgenommen werden, weil die Schulden getilgt oder sichergestellt sind und ein Jahr seit der Gläubigeraufforderung in den Gesellschaftsblättern abgelaufen ist.",
    .all [.check "Seit der Gläubigeraufforderung ist mindestens ein Jahr verstrichen" (12 <= f.monthsSinceCreditorInvitation),
      fact sperrjahrSource "Die Schulden der Gesellschaft sind getilgt oder sichergestellt" f.debtsDischargedOrSecured], none⟩

def disputedCreditorSecurityRule (f : Facts) : Branch String :=
  ⟨"gmbh-73-disputed-creditor-security", [disputedSecuritySource], f.subject,
    "Die Verteilung darf erfolgen, weil dem Gläubiger einer streitigen oder nicht ausführbaren Verbindlichkeit Sicherheit geleistet ist.",
    .all [fact disputedSecuritySource "Die Berichtigung einer Verbindlichkeit ist zur Zeit nicht ausführbar oder eine Verbindlichkeit ist streitig" f.disputedOrNonExecutableObligation,
      fact disputedSecuritySource "Dem Gläubiger ist Sicherheit geleistet" f.securityProvidedToCreditor], none⟩

def registerClosingRule (f : Facts) : Branch String :=
  ⟨"gmbh-74-register-closing", [closingSource], f.subject,
    "Nach Beendigung der Liquidation und gelegter Schlußrechnung haben die Liquidatoren den Schluß der Liquidation zur Eintragung in das Handelsregister anzumelden und die Gesellschaft ist zu löschen.",
    .all [fact closingSource "Die Liquidation ist beendet und die Schlußrechnung ist gelegt" f.liquidationEndedAndFinalAccount], none⟩

def booksRetentionRule (f : Facts) : Branch String :=
  ⟨"gmbh-74-books-ten-years", [booksSource], f.subject,
    "Die Bücher und Schriften sind nach Beendigung der Liquidation für die Dauer von zehn Jahren einem Gesellschafter oder Dritten in Verwahrung zu geben.",
    .all [.check "Die Bücher und Schriften werden mindestens zehn Jahre verwahrt" (10 <= f.booksRetentionYears),
      fact booksSource "Die Bücher und Schriften sind einem Gesellschafter oder einem Dritten in Verwahrung gegeben" f.booksGivenToShareholderOrThird], none⟩

def nullityActionRule (f : Facts) : Branch String :=
  ⟨"gmbh-75-nullity-action", [nullityActionSource], f.subject,
    "Die Gesellschaft kann für nichtig erklärt werden, weil der Gesellschaftsvertrag keine Bestimmung über die Höhe des Stammkapitals oder über den Gegenstand des Unternehmens enthält oder die Bestimmungen über den Gegenstand nichtig sind.",
    .all [.any [fact nullityActionSource "Der Gesellschaftsvertrag enthält keine Bestimmung über die Höhe des Stammkapitals oder über den Gegenstand des Unternehmens" f.contractLacksCapitalOrObject,
        fact nullityActionSource "Die Bestimmungen des Gesellschaftsvertrags über den Gegenstand des Unternehmens sind nichtig" f.objectProvisionsVoid],
      fact nullityActionSource "Der Kläger ist Gesellschafter, Geschäftsführer oder Mitglied eines bestellten Aufsichtsrats" f.nullityClaimantAuthorized], none⟩

def cureObjectDefectRule (f : Facts) : Branch String :=
  ⟨"gmbh-76-cure-object-defect", [cureSource], f.subject,
    "Ein Mangel, der die Bestimmungen über den Gegenstand des Unternehmens betrifft, kann durch einstimmigen Beschluß der Gesellschafter geheilt werden.",
    .all [.check "Mindestens ein Gesellschafter ist vorhanden" (0 < f.shareholderCount),
      fact cureSource "Es liegt ein Mangel vor, der die Bestimmungen über den Gegenstand des Unternehmens betrifft" f.objectDefect,
      fact cureSource "Der Heilungsbeschluß der Gesellschafter ist einstimmig" f.unanimousResolution], none⟩

def contributionsForObligationsRule (f : Facts) : Branch String :=
  ⟨"gmbh-77-contributions-for-obligations", [contributionsSource], f.subject,
    "Die Gesellschafter haben die versprochenen Einzahlungen zu leisten, soweit dies zur Erfüllung der eingegangenen Verbindlichkeiten erforderlich ist.",
    .all [.check "Der erforderliche Betrag ist positiv und durch die versprochenen Einzahlungen gedeckt" (0 < f.neededAmount && f.neededAmount <= f.promisedTotal),
      fact contributionsSource "Die Nichtigkeit der Gesellschaft ist in das Handelsregister eingetragen" f.registeredNullity,
      fact contributionsSource "Die Einzahlungen sind zur Erfüllung der eingegangenen Verbindlichkeiten erforderlich" f.promisedPaymentsRequired], none⟩

def findings (f : Facts) : List (Branch String) :=
  [expiryOfTimeRule f, resolutionThreeQuartersRule f, resolutionContractOtherwiseRule f,
    insolvencyOpeningRule f, insolvencyContinuationRule f, deletionForLackAssetsRule f,
    courtDissolutionGroundRule f, courtDissolutionStandingRule f, seatCourtRule f,
    registerDissolutionRule f, announcementRule f, directorsLiquidationRule f,
    courtAppointmentRule f, removalByResolutionRule f, liquidatorTasksRule f,
    proRataDistributionRule f, sperrjahrDistributionRule f, disputedCreditorSecurityRule f,
    registerClosingRule f, booksRetentionRule f, nullityActionRule f, cureObjectDefectRule f,
    contributionsForObligationsRule f]

namespace Examples

private def base : Facts := {
  contractualTimeExpired := .yes
  resolutionPassed := .yes
  contractOtherwiseResolution := .no
  votesFor := 75
  votesCast := 100
  insolvencyOpened := .yes
  insolvencyEndsPreservingCompany := .yes
  continuationResolved := .yes
  deletionForLackAssets := .yes
  courtDissolutionGround := .yes
  dissolutionActionShare := 2500
  liquidatorApplicationShare := 2500
  capital := 25000
  actionDirectedAgainstCompany := .yes
  landgerichtAtSeatCompetent := .yes
  dissolutionOccurred := .yes
  registerExceptionApplies := .no
  announcedInGesellschaftsblaetter := .yes
  creditorsInvited := .yes
  liquidationTransferredToOthers := .no
  insolvencyLiquidationException := .no
  courtAppointmentImportantReason := .yes
  nonCourtLiquidator := .yes
  removalResolutionPassed := .yes
  liquidatorTasksEstablished := .yes
  share := 250
  sumShares := 1000
  distributableAmount := 1000
  payoutAmount := 250
  assetDistributionUnderway := .yes
  monthsSinceCreditorInvitation := 12
  debtsDischargedOrSecured := .yes
  disputedOrNonExecutableObligation := .yes
  securityProvidedToCreditor := .yes
  liquidationEndedAndFinalAccount := .yes
  booksRetentionYears := 10
  booksGivenToShareholderOrThird := .yes
  contractLacksCapitalOrObject := .yes
  objectProvisionsVoid := .no
  nullityClaimantAuthorized := .yes
  objectDefect := .yes
  unanimousResolution := .yes
  shareholderCount := 3
  registeredNullity := .yes
  promisedPaymentsRequired := .yes
  neededAmount := 400
  promisedTotal := 1000 }

private def openBranch (branch : Branch String) : Bool :=
  !branch.supported && !branch.guard.established false

theorem dissolutionGroundsCases :
    (expiryOfTimeRule base).supported = true ∧
    (expiryOfTimeRule { base with contractualTimeExpired := .no }).supported = false ∧
    (resolutionThreeQuartersRule base).supported = true ∧
    (resolutionThreeQuartersRule { base with votesFor := 74 }).supported = false ∧
    (resolutionContractOtherwiseRule { base with contractOtherwiseResolution := .yes, votesFor := 40 }).supported = true ∧
    (resolutionThreeQuartersRule { base with contractOtherwiseResolution := .yes }).supported = false ∧
    (insolvencyOpeningRule base).supported = true ∧
    (insolvencyContinuationRule base).supported = true ∧
    (insolvencyContinuationRule { base with continuationResolved := .no }).supported = false ∧
    openBranch (insolvencyContinuationRule { base with insolvencyEndsPreservingCompany := .unknown }) = true ∧
    (deletionForLackAssetsRule base).supported = true ∧
    (deletionForLackAssetsRule { base with deletionForLackAssets := .no }).supported = false := by decide

theorem courtAndRegistrationCases :
    (courtDissolutionGroundRule base).supported = true ∧
    (courtDissolutionGroundRule { base with courtDissolutionGround := .no }).supported = false ∧
    (courtDissolutionStandingRule base).supported = true ∧
    (courtDissolutionStandingRule { base with dissolutionActionShare := 2250 }).supported = false ∧
    (courtDissolutionStandingRule { base with actionDirectedAgainstCompany := .no }).supported = false ∧
    (seatCourtRule base).supported = true ∧
    openBranch (seatCourtRule { base with landgerichtAtSeatCompetent := .unknown }) = true ∧
    (registerDissolutionRule base).supported = true ∧
    (registerDissolutionRule { base with registerExceptionApplies := .yes }).supported = false ∧
    (announcementRule base).supported = true ∧
    (announcementRule { base with creditorsInvited := .no }).supported = false ∧
    (announcementRule { base with announcedInGesellschaftsblaetter := .no }).supported = false := by decide

theorem liquidatorsAndDistributionCases :
    (directorsLiquidationRule base).supported = true ∧
    (directorsLiquidationRule { base with liquidationTransferredToOthers := .yes }).supported = false ∧
    (directorsLiquidationRule { base with insolvencyLiquidationException := .yes }).supported = false ∧
    (courtAppointmentRule base).supported = true ∧
    (courtAppointmentRule { base with liquidatorApplicationShare := 2250 }).supported = false ∧
    (courtAppointmentRule { base with courtAppointmentImportantReason := .no }).supported = false ∧
    (removalByResolutionRule base).supported = true ∧
    (removalByResolutionRule { base with nonCourtLiquidator := .no }).supported = false ∧
    (liquidatorTasksRule base).supported = true ∧
    (liquidatorTasksRule { base with liquidatorTasksEstablished := .no }).supported = false ∧
    (proRataDistributionRule base).supported = true ∧
    (proRataDistributionRule { base with payoutAmount := 251 }).supported = false ∧
    (sperrjahrDistributionRule base).supported = true ∧
    (sperrjahrDistributionRule { base with monthsSinceCreditorInvitation := 11 }).supported = false ∧
    (sperrjahrDistributionRule { base with debtsDischargedOrSecured := .no }).supported = false ∧
    openBranch (sperrjahrDistributionRule { base with debtsDischargedOrSecured := .unknown }) = true ∧
    (disputedCreditorSecurityRule base).supported = true ∧
    (disputedCreditorSecurityRule { base with securityProvidedToCreditor := .no }).supported = false := by decide

theorem closingNullityAndContributionsCases :
    (registerClosingRule base).supported = true ∧
    (registerClosingRule { base with liquidationEndedAndFinalAccount := .no }).supported = false ∧
    (booksRetentionRule base).supported = true ∧
    (booksRetentionRule { base with booksRetentionYears := 9 }).supported = false ∧
    (nullityActionRule base).supported = true ∧
    (nullityActionRule { base with contractLacksCapitalOrObject := .no, objectProvisionsVoid := .yes }).supported = true ∧
    (nullityActionRule { base with contractLacksCapitalOrObject := .no }).supported = false ∧
    (nullityActionRule { base with nullityClaimantAuthorized := .no }).supported = false ∧
    (cureObjectDefectRule base).supported = true ∧
    (cureObjectDefectRule { base with unanimousResolution := .no }).supported = false ∧
    (cureObjectDefectRule { base with shareholderCount := 0 }).supported = false ∧
    openBranch (cureObjectDefectRule { base with unanimousResolution := .unknown }) = true ∧
    (contributionsForObligationsRule base).supported = true ∧
    (contributionsForObligationsRule { base with neededAmount := 1001 }).supported = false ∧
    (contributionsForObligationsRule { base with promisedPaymentsRequired := .no }).supported = false := by decide

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"gmbh-dissolution-" ++ id, description, findings, none, [],
    ["Beträge, Stimmenzahlen, Monate und Evidence-Felder sind synthetische Fallprämissen; unbestimmte Begriffe bleiben Evidence."]⟩

def cases : List PackageCase := [
  demo "resolution-three-quarters" "Auflösungsbeschluss mit drei Vierteln der abgegebenen Stimmen ohne abweichende Bestimmung im Gesellschaftsvertrag; Löschung, Gerichtsgründe und Liquidation sind festgestellt."
    (findings base),
  demo "resolution-contract-otherwise" "Der Gesellschaftsvertrag bestimmt für den Auflösungsbeschluß ein anderes; die Dreiviertelmehrheit ist nicht erreicht."
    (findings { base with contractOtherwiseResolution := .yes, votesFor := 40 }),
  demo "court-action-nine-percent" "Die klagenden und die antragstellenden Gesellschafter halten nur neun Prozent des Stammkapitals."
    (findings { base with dissolutionActionShare := 2250, liquidatorApplicationShare := 2250 }),
  demo "sperrjahr-month-11" "Seit der Gläubigeraufforderung in den Gesellschaftsblättern sind erst elf Monate verstrichen; die Schulden sind getilgt."
    (findings { base with monthsSinceCreditorInvitation := 11 }),
  demo "distribution-after-sperrjahr" "Nach vierzehn Monaten sind die Schulden sichergestellt; einem streitigen Gläubiger ist Sicherheit geleistet und die Auszahlung folgt dem Anteil."
    (findings { base with monthsSinceCreditorInvitation := 14 }),
  demo "books-retention-9-years" "Die Bücher und Schriften werden nur für neun Jahre in Verwahrung gegeben."
    (findings { base with booksRetentionYears := 9 }),
  demo "nullity-healed-unanimous" "Die Bestimmungen über den Gegenstand des Unternehmens sind nichtig; ein einstimmiger Gesellschafterbeschluß heilt den Mangel."
    (findings { base with contractLacksCapitalOrObject := .no, objectProvisionsVoid := .yes }),
  demo "grounds-and-debts-open" "Ob ein wichtiger Grund für die gerichtliche Auflösung vorliegt und ob die Schulden sichergestellt sind, bleibt offen."
    (findings { base with courtDissolutionGround := .unknown, debtsDischargedOrSecured := .unknown, unanimousResolution := .unknown })
]

end Examples

def package : Package :=
  ⟨"dissolution-and-liquidation", "Auflösungsgründe, gerichtliche Auflösung, Liquidatoren, Vermögensverteilung, Sperrjahr, Schluss und Nichtigkeit (§§ 60, 61, 65, 66, 70, 72–77 GmbHG)", Examples.cases⟩

end GermanLegalLean.GmbHG.DissolutionAndLiquidation
