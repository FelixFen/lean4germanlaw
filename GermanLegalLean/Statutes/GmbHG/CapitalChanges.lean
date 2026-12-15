import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.GmbHG.CapitalChanges

open BGB (Branch Package PackageCase)

abbrev amendmentByResolutionSource := "gmbh.53.1.1.amendment-only-by-resolution"
abbrev threeQuartersSource := "gmbh.53.2.1.three-quarters-majority"
abbrev furtherRequirementsSource := "gmbh.53.2.2.further-requirements-in-contract"
abbrev notarialRecordingSource := "gmbh.53.3.1.notarial-recording-of-resolution"
abbrev unanimousFormSource := "gmbh.53.3.2.unanimous-resolution-analogous-form"
abbrev dutyIncreaseSource := "gmbh.53.4.1.duty-increase-only-with-all-consent"
abbrev registerAmendmentSource := "gmbh.54.1.1.register-the-amendment"
abbrev fullTextCertificateSource := "gmbh.54.1.2.full-contract-text-with-notary-certificate"
abbrev noEffectBeforeRegistrationSource := "gmbh.54.3.1.no-effect-before-registration-at-seat"
abbrev takeoverDeclarationSource := "gmbh.55.1.1.notarial-takeover-declaration"
abbrev videoCommunicationSource := "gmbh.55.1.2.takeover-declaration-by-video"
abbrev admittedPersonsSource := "gmbh.55.2.1.admitted-existing-shareholders-or-joining-persons"
abbrev furtherShareSource := "gmbh.55.3.1.existing-shareholder-acquires-further-share"
abbrev nominalAnalogousSource := "gmbh.55.4.1.nominal-amounts-and-limitation-applied-to-new-shares"
abbrev inKindFixedSource := "gmbh.56.1.1.in-kind-object-and-nominal-fixed-in-resolution"
abbrev fixationInDeclarationSource := "gmbh.56.1.2.fixation-included-in-takeover-declaration"
abbrev analogousApplication56Source := "gmbh.56.2.1.analogous-application-of-sections-9-and-19"
abbrev publicationSource := "gmbh.58.1.1.no1.publication-and-creditor-invitation"
abbrev satisfySecureSource := "gmbh.58.1.1.no2.satisfy-or-secure-objecting-creditors"
abbrev oneYearSource := "gmbh.58.1.1.no3.no-registration-before-one-year"
abbrev submitAssuranceSource := "gmbh.58.1.1.no4.submit-publication-and-directors-assurance"
abbrev minimumUntouchedSource := "gmbh.58.2.1.minimum-capital-remains-untouched"
abbrev remainingNominalsSource := "gmbh.58.2.2.remaining-nominals-not-below-statutory-minimum"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]

/-- Sachverhalt zu §§ 53–56, 58 GmbHG. Unbestimmte Rechtsbegriffe gehen als
    `Evidence` ein; Stimmenzahlen, Beträge und Fristen sind `Nat`-Werte. -/
structure Facts where
  subject : String := "GmbH"
  votesFor : Nat := 0
  votesCast : Nat := 0
  byShareholderResolution : Evidence := .unknown
  furtherRequirementsMet : Evidence := .unknown
  notariallyRecorded : Evidence := .unknown
  unanimousResolution : Evidence := .unknown
  videoCommunicationUsed : Evidence := .unknown
  dutiesIncreased : Evidence := .unknown
  allAffectedConsent : Evidence := .unknown
  submittedForRegistration : Evidence := .unknown
  fullTextWithNotaryCertificate : Evidence := .unknown
  registeredAtSeat : Evidence := .unknown
  takeoverDeclarationNotarial : Evidence := .unknown
  admittedToTakeover : Evidence := .unknown
  alreadyShareholder : Evidence := .unknown
  nominalRulesAppliedAnalogously : Evidence := .unknown
  newShareNominal : Nat := 0
  inKindObjectFixed : Evidence := .unknown
  inKindNominalFixed : Evidence := .unknown
  fixationInTakeoverDeclaration : Evidence := .unknown
  analogousApplication56 : Evidence := .unknown
  publishedInGazette : Evidence := .unknown
  creditorsInvited : Evidence := .unknown
  knownCreditorsNotified : Evidence := .unknown
  objectingCreditorsSatisfiedOrSecured : Evidence := .unknown
  monthsSinceInvitation : Nat := 0
  publicationSubmitted : Evidence := .unknown
  directorsAssuranceGiven : Evidence := .unknown
  reductionForRepaymentOrWaiver : Evidence := .unknown
  newCapital : Nat := 0
  minRemainingNominal : Nat := 0
  deriving Repr

def Facts.amendmentResolution (f : Facts) : Branch String :=
  ⟨"cap-amendment-resolution", [amendmentByResolutionSource, threeQuartersSource, furtherRequirementsSource],
   f.subject, "Die Satzungsänderung ist durch Gesellschafterbeschluss mit der erforderlichen Mehrheit beschlossen.",
   .all [fact amendmentByResolutionSource "Die Abänderung erfolgt durch Beschluss der Gesellschafter" f.byShareholderResolution,
     .check "Mindestens drei Viertel der abgegebenen Stimmen stimmen dafür (abgegebene Stimmen größer null und 4 mal Dafürstimmen mindestens 3 mal abgegebene Stimmen)"
       (f.votesCast > 0 && 4 * f.votesFor >= 3 * f.votesCast),
     fact furtherRequirementsSource "Weitere Erfordernisse des Gesellschaftsvertrags sind erfüllt" f.furtherRequirementsMet],
   none⟩

def Facts.notarialRecording (f : Facts) : Branch String :=
  ⟨"cap-notarial-recording", [notarialRecordingSource], f.subject,
   "Der Beschluss über die Satzungsänderung ist notariell beurkundet.",
   fact notarialRecordingSource "Der Beschluss ist notariell beurkundet" f.notariallyRecorded, none⟩

/-- § 53 Abs. 3 Satz 2 verweist auf § 2 Abs. 3 Satz 1, 3 und 4; die Beurkundung
    kann nach § 55 Abs. 1 Satz 2 per Video erfolgen. Beides geht als Evidence ein. -/
def Facts.unanimousVideoForm (f : Facts) : Branch String :=
  ⟨"cap-unanimous-video-form", [notarialRecordingSource, unanimousFormSource, videoCommunicationSource], f.subject,
   "Bei einstimmiger Beschlussfassung ist § 2 Abs. 3 Satz 1, 3 und 4 entsprechend anzuwenden; die notarielle Aufnahme oder Beglaubigung kann mittels Videokommunikation erfolgen.",
   .all [fact unanimousFormSource "Die Beschlussfassung erfolgt einstimmig" f.unanimousResolution,
     fact notarialRecordingSource "Der Beschluss ist notariell beurkundet" f.notariallyRecorded,
     fact videoCommunicationSource "Die notarielle Aufnahme oder Beglaubigung erfolgt mittels Videokommunikation nach den §§ 16a bis 16e und 40a BeurkG" f.videoCommunicationUsed],
   none⟩

def Facts.dutyIncreaseConsent (f : Facts) : Branch String :=
  ⟨"cap-duty-increase-consent", [dutyIncreaseSource], f.subject,
   "Die Vermehrung der den Gesellschaftern obliegenden Leistungen ist nur mit Zustimmung sämtlicher beteiligter Gesellschafter beschlossen.",
   .all [fact dutyIncreaseSource "Die Leistungen der Gesellschafter werden vermehrt" f.dutiesIncreased,
     fact dutyIncreaseSource "Sämtliche beteiligte Gesellschafter stimmen der Vermehrung zu" f.allAffectedConsent],
   none⟩

def Facts.registration (f : Facts) : Branch String :=
  ⟨"cap-registration", [registerAmendmentSource, fullTextCertificateSource, noEffectBeforeRegistrationSource],
   f.subject,
   "Die Satzungsänderung ist zur Eintragung angemeldet, der vollständige Wortlaut ist mit notarieller Bescheinigung beigefügt und die Eintragung am Sitz ist erfolgt.",
   .all [fact registerAmendmentSource "Die Abänderung ist zur Eintragung in das Handelsregister angemeldet" f.submittedForRegistration,
     fact fullTextCertificateSource "Der vollständige Wortlaut ist mit Bescheinigung eines Notars versehen" f.fullTextWithNotaryCertificate,
     fact noEffectBeforeRegistrationSource "Die Abänderung ist in das Handelsregister des Sitzes eingetragen" f.registeredAtSeat],
   none⟩

def Facts.noEffectBeforeRegistration (f : Facts) : Branch String :=
  ⟨"cap-no-effect-before-registration", [registerAmendmentSource, noEffectBeforeRegistrationSource], f.subject,
   "Die Satzungsänderung hat keine rechtliche Wirkung, bevor sie in das Handelsregister des Sitzes der Gesellschaft eingetragen ist.",
   .all [fact registerAmendmentSource "Die Abänderung ist zur Eintragung in das Handelsregister angemeldet" f.submittedForRegistration,
     Guard.deny (fact noEffectBeforeRegistrationSource "Die Abänderung ist in das Handelsregister des Sitzes eingetragen" f.registeredAtSeat)],
   none⟩

def Facts.takeover (f : Facts) : Branch String :=
  ⟨"cap-takeover", [takeoverDeclarationSource, admittedPersonsSource], f.subject,
   "Der Geschäftsanteil am erhöhten Kapital ist durch notariell aufgenommene oder beglaubigte Erklärung übernommen; zugelassen sind bisherige Gesellschafter oder andere Personen, die durch die Übernahme ihren Beitritt erklären.",
   .all [fact takeoverDeclarationSource "Zur Übernahme liegt eine notariell aufgenommene oder beglaubigte Erklärung des Übernehmers vor" f.takeoverDeclarationNotarial,
     fact admittedPersonsSource "Der Übernehmer ist bisheriger Gesellschafter oder erklärt durch die Übernahme seinen Beitritt" f.admittedToTakeover],
   none⟩

def Facts.furtherShare (f : Facts) : Branch String :=
  ⟨"cap-further-share", [takeoverDeclarationSource, furtherShareSource], f.subject,
   "Der der Gesellschaft bereits angehörende Gesellschafter erwirbt einen weiteren Geschäftsanteil.",
   .all [fact furtherShareSource "Der Übernehmer gehört der Gesellschaft bereits an" f.alreadyShareholder,
     fact takeoverDeclarationSource "Zur Übernahme liegt eine notariell aufgenommene oder beglaubigte Erklärung des Übernehmers vor" f.takeoverDeclarationNotarial],
   none⟩

/-- § 55 Abs. 4 verweist auf § 5 Abs. 2 und 3 sowie § 19 Abs. 6; die entsprechende
    Anwendung geht als Evidence ein, der volle Eurobetrag wird als Nat geprüft. -/
def Facts.nominalAnalogous (f : Facts) : Branch String :=
  ⟨"cap-nominal-analogous", [nominalAnalogousSource], f.subject,
   "Die Bestimmungen über die Nennbeträge der Geschäftsanteile und über die Verjährung des Anspruchs auf Leistung der Einlagen sind auch hinsichtlich der neuen Geschäftsanteile anzuwenden.",
   .all [fact nominalAnalogousSource "Die Bestimmungen in § 5 Abs. 2 und 3 und § 19 Abs. 6 werden auch auf die neuen Geschäftsanteile angewandt" f.nominalRulesAppliedAnalogously,
     .check "Der Nennbetrag des neuen Geschäftsanteils beträgt mindestens einen Euro" (f.newShareNominal >= 1)],
   none⟩

/-- § 56 Abs. 2 verweist auf die §§ 9 und 19 Abs. 2 Satz 2 und Abs. 4; die
    entsprechende Anwendung geht als Evidence ein. -/
def Facts.inKindIncrease (f : Facts) : Branch String :=
  ⟨"cap-in-kind-increase", [inKindFixedSource, fixationInDeclarationSource, analogousApplication56Source], f.subject,
   "Bei Sollen Sacheinlagen geleistet werden, sind Gegenstand und Nennbetrag im Beschluss über die Erhöhung des Stammkapitals festgesetzt und in die Erklärung des Übernehmers aufgenommen; die §§ 9 und 19 Abs. 2 Satz 2 und Abs. 4 finden entsprechende Anwendung.",
   .all [fact inKindFixedSource "Der Gegenstand der Sacheinlage ist im Erhöhungsbeschluss festgesetzt" f.inKindObjectFixed,
     fact inKindFixedSource "Der Nennbetrag des Geschäftsanteils, auf den sich die Sacheinlage bezieht, ist im Erhöhungsbeschluss festgesetzt" f.inKindNominalFixed,
     fact fixationInDeclarationSource "Die Festsetzung ist in die Erklärung des Übernehmers nach § 55 Abs. 1 aufgenommen" f.fixationInTakeoverDeclaration,
     fact analogousApplication56Source "Die §§ 9 und 19 Abs. 2 Satz 2 und Abs. 4 finden entsprechende Anwendung" f.analogousApplication56],
   none⟩

def Facts.reductionCreditors (f : Facts) : Branch String :=
  ⟨"cap-reduction-creditors", [publicationSource, satisfySecureSource, submitAssuranceSource], f.subject,
   "Der Herabsetzungsbeschluss ist in den Gesellschaftsblättern bekanntgemacht, Gläubiger sind zur Meldung aufgefordert und bekannte Gläubiger besonders benachrichtigt; widersprechende Gläubiger sind befriedigt oder sichergestellt; Bekanntmachung und Versicherung der Geschäftsführer sind eingereicht.",
   .all [fact publicationSource "Der Herabsetzungsbeschluss ist in den Gesellschaftsblättern bekanntgemacht" f.publishedInGazette,
     fact publicationSource "Die Gläubiger sind in der Bekanntmachung zur Meldung aufgefordert" f.creditorsInvited,
     fact publicationSource "Bekannte Gläubiger sind durch besondere Mitteilung zur Anmeldung aufgefordert" f.knownCreditorsNotified,
     fact satisfySecureSource "Gläubiger, die sich melden und nicht zustimmen, sind befriedigt oder sichergestellt" f.objectingCreditorsSatisfiedOrSecured,
     fact submitAssuranceSource "Die Bekanntmachung des Beschlusses ist mit der Anmeldung eingereicht" f.publicationSubmitted,
     fact submitAssuranceSource "Die Geschäftsführer haben die Versicherung über Befriedigung oder Sicherstellung abgegeben" f.directorsAssuranceGiven],
   none⟩

/-- § 58 Abs. 2 Satz 2 wird für den gewöhnlichen Fall über das verbleibende
    Stammkapital (mindestens 25000) und volle Eurobeträge (`Nat`) abgebildet;
    die vereinfachte Herabsetzung nach § 58a ist außerhalb des Pakets. -/
def Facts.reductionTimingAndCapital (f : Facts) : Branch String :=
  ⟨"cap-reduction-timing-capital", [oneYearSource, minimumUntouchedSource, remainingNominalsSource], f.subject,
   "Die Anmeldung erfolgt nicht vor Ablauf eines Jahres seit der Aufforderung der Gläubiger; der Mindestbetrag des Stammkapitals bleibt unberührt und die verbleibenden Nennbeträge gehen nicht unter den Betrag des § 5 Abs. 2 und 3 herab.",
   .all [.check "Seit der Aufforderung der Gläubiger in den Gesellschaftsblättern ist mindestens ein Jahr verstrichen (Monate mindestens 12)" (f.monthsSinceInvitation >= 12),
     .check "Das Stammkapital nach der Herabsetzung erreicht mindestens 25000 Euro" (f.newCapital >= 25000),
     fact remainingNominalsSource "Die Herabsetzung erfolgt zum Zweck der Zurückzahlung von Einlagen oder zum Zweck des Erlasses zu leistender Einlagen" f.reductionForRepaymentOrWaiver,
     .check "Die verbleibenden Nennbeträge betragen je Geschäftsanteil mindestens einen vollen Euro" (f.minRemainingNominal >= 1)],
   none⟩

def Facts.findings (f : Facts) : List (Branch String) :=
  [f.amendmentResolution, f.notarialRecording, f.unanimousVideoForm, f.dutyIncreaseConsent,
   f.registration, f.noEffectBeforeRegistration, f.takeover, f.furtherShare, f.nominalAnalogous,
   f.inKindIncrease, f.reductionCreditors, f.reductionTimingAndCapital]

namespace Examples

def base : Facts := {
  subject := "GmbH", votesFor := 100, votesCast := 100,
  byShareholderResolution := .yes, furtherRequirementsMet := .yes, notariallyRecorded := .yes,
  unanimousResolution := .yes, videoCommunicationUsed := .yes, dutiesIncreased := .yes,
  allAffectedConsent := .yes, submittedForRegistration := .yes, fullTextWithNotaryCertificate := .yes,
  registeredAtSeat := .yes, takeoverDeclarationNotarial := .yes, admittedToTakeover := .yes,
  alreadyShareholder := .yes, nominalRulesAppliedAnalogously := .yes, newShareNominal := 5000,
  inKindObjectFixed := .yes, inKindNominalFixed := .yes, fixationInTakeoverDeclaration := .yes,
  analogousApplication56 := .yes, publishedInGazette := .yes, creditorsInvited := .yes,
  knownCreditorsNotified := .yes, objectingCreditorsSatisfiedOrSecured := .yes, monthsSinceInvitation := 12,
  publicationSubmitted := .yes, directorsAssuranceGiven := .yes, reductionForRepaymentOrWaiver := .yes,
  newCapital := 30000, minRemainingNominal := 1000 }

def amendment75 : Facts := { base with votesFor := 75 }

def amendment74 : Facts := { base with votesFor := 74 }

def unanimousVideo : Facts := base

def beforeRegistration : Facts := { base with registeredAtSeat := .no }

def inKindFixationMissing : Facts := { base with fixationInTakeoverDeclaration := .no }

def reduction11Months : Facts := { base with monthsSinceInvitation := 11 }

def reductionBelowMinimum : Facts := { base with newCapital := 24000 }

def openAmendment : Facts := { base with byShareholderResolution := .unknown }

private def openBranch (branch : Branch String) : Bool :=
  !branch.supported && !branch.guard.established false

theorem amendment_majority_cases :
    amendment75.amendmentResolution.supported = true ∧
    amendment74.amendmentResolution.supported = false ∧
    openBranch openAmendment.amendmentResolution = true := by decide

theorem registration_effect_cases :
    base.registration.supported = true ∧
    beforeRegistration.noEffectBeforeRegistration.supported = true ∧
    beforeRegistration.registration.supported = false := by decide

theorem unanimous_and_duty_cases :
    unanimousVideo.unanimousVideoForm.supported = true ∧
    base.dutyIncreaseConsent.supported = true ∧
    ({ base with allAffectedConsent := .no } : Facts).dutyIncreaseConsent.supported = false := by decide

theorem takeover_and_in_kind_cases :
    base.takeover.supported = true ∧
    base.furtherShare.supported = true ∧
    base.nominalAnalogous.supported = true ∧
    base.inKindIncrease.supported = true ∧
    inKindFixationMissing.inKindIncrease.supported = false := by decide

theorem reduction_cases :
    base.reductionCreditors.supported = true ∧
    base.reductionTimingAndCapital.supported = true ∧
    reduction11Months.reductionTimingAndCapital.supported = false ∧
    reductionBelowMinimum.reductionTimingAndCapital.supported = false := by decide

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"gmbh-cap-" ++ id, description, findings, none, [],
    ["Stimmen, Beträge und Fristen sind als Nat-Werte festgestellt; Form, Zustimmung, Veröffentlichung und die entsprechenden Anwendungen gehen als Evidence ein."]⟩

def cases : List PackageCase := [
  demo "amendment-75" "Satzungsänderung mit 75 von 100 abgegebenen Stimmen, notariell beurkundet, angemeldet und eingetragen; Kapitalerhöhung und Herabsetzung sind vollständig vorbereitet."
    amendment75.findings,
  demo "amendment-74" "Satzungsänderung mit nur 74 von 100 abgegebenen Stimmen; die erforderliche Dreiviertelmehrheit wird verfehlt."
    amendment74.findings,
  demo "unanimous-video" "Einstimmiger Beschluss, Vermehrung der Gesellschafterpflichten mit Zustimmung aller Beteiligten, Beurkundung mittels Videokommunikation."
    unanimousVideo.findings,
  demo "before-registration" "Die Satzungsänderung ist angemeldet, aber noch nicht in das Handelsregister des Sitzes eingetragen."
    beforeRegistration.findings,
  demo "in-kind-fixation-missing" "Kapitalerhöhung mit Sacheinlagen, deren Festsetzung nicht in die Übernahmeerklärung aufgenommen ist."
    inKindFixationMissing.findings,
  demo "reduction-12-months" "Herabsetzung zwölf Monate nach Gläubigeraufforderung, Stammkapital danach 30000 Euro, Gläubiger befriedigt oder sichergestellt."
    base.findings,
  demo "reduction-11-months" "Herabsetzung wird elf Monate nach der Gläubigeraufforderung zur Eintragung angemeldet."
    reduction11Months.findings,
  demo "reduction-below-minimum" "Herabsetzung zwölf Monate nach Gläubigeraufforderung, das Stammkapital sinkt auf 24000 Euro."
    reductionBelowMinimum.findings,
  demo "open-amendment" "Ob die Abänderung durch einen Gesellschafterbeschluss erfolgt ist, bleibt ungeklärt."
    openAmendment.findings
]

end Examples

def package : Package :=
  ⟨"capital-changes", "Satzungsänderung, Kapitalerhöhung und Kapitalherabsetzung nach §§ 53–56, 58 GmbHG", Examples.cases⟩

end GermanLegalLean.GmbHG.CapitalChanges
