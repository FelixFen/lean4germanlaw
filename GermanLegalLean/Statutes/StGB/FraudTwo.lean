import GermanLegalLean.Statutes.StGB.Mitigation

namespace GermanLegalLean.StGB.FraudTwo

open BGB (Branch Package PackageCase)
open Mitigation (Range)

abbrev s264_1_pun := "stgb.264.1.1.punishment-for-subsidy-fraud"
abbrev s264_1n1 := "stgb.264.1.1.1.false-or-incomplete-statements-to-the-subsidy-giver"
abbrev s264_1n2 := "stgb.264.1.1.2.use-contrary-to-a-restriction-on-use"
abbrev s264_1n3 := "stgb.264.1.1.3.leaving-the-subsidy-giver-unaware"
abbrev s264_1n4 := "stgb.264.1.1.4.use-of-a-certificate-obtained-by-false-statements"
abbrev s264_2s1 := "stgb.264.2.1.punishment-in-especially-serious-cases"
abbrev s264_2s2 := "stgb.264.2.2.especially-serious-case-as-a-rule"
abbrev s264_2n1 := "stgb.264.2.2.1.gross-self-interest-or-forged-documents-and-subsidy-of-great-extent"
abbrev s264_2n2 := "stgb.264.2.2.2.abuse-of-powers-or-position-as-an-official"
abbrev s264_2n3 := "stgb.264.2.2.3.exploiting-the-help-of-an-abusing-official"
abbrev s264_3 := "stgb.264.3.1.gang-and-commercial-subsidy-fraud-as-in-section-263-paragraph-5"
abbrev s264_4 := "stgb.264.4.1.attempt-of-use-contrary-to-a-restriction"
abbrev s264_5 := "stgb.264.5.1.reckless-subsidy-fraud"
abbrev s264_6s1 := "stgb.264.6.1.no-punishment-where-the-grant-is-prevented-voluntarily"
abbrev s264_6s2 := "stgb.264.6.2.no-punishment-where-the-grant-fails-and-the-offender-seriously-tries-to-prevent-it"
abbrev s264_7s1 := "stgb.264.7.1.court-may-deny-capacity-for-public-office-and-electoral-rights"
abbrev s264_7s2 := "stgb.264.7.2.objects-to-which-the-offence-relates-may-be-confiscated"
abbrev s264_8_intro := "stgb.264.8.1.definition-of-a-subsidy"
abbrev s264_8n1 := "stgb.264.8.1.1.public-funds-under-federal-or-state-law-to-businesses"
abbrev s264_8n1a := "stgb.264.8.1.1.a.at-least-in-part-without-consideration-at-market-terms"
abbrev s264_8n1b := "stgb.264.8.1.1.b.meant-to-promote-the-economy"
abbrev s264_8n2 := "stgb.264.8.1.2.public-funds-under-the-law-of-the-european-union"
abbrev s264_8s2 := "stgb.264.8.2.public-enterprise-counts-as-business-or-enterprise"
abbrev s264_9_intro := "stgb.264.9.1.definition-of-facts-relevant-to-the-subsidy"
abbrev s264_9n1 := "stgb.264.9.1.1.facts-designated-as-relevant-by-or-under-a-statute"
abbrev s264_9n2 := "stgb.264.9.1.2.facts-on-which-the-subsidy-legally-depends"
abbrev s264a_1n1 := "stgb.264a.1.1.1.distribution-of-securities-subscription-rights-or-shares"
abbrev s264a_1n2 := "stgb.264a.1.1.2.offer-to-increase-the-contribution-to-such-shares"
abbrev s264a_1_act := "stgb.264a.1.1.false-favourable-statements-or-concealing-unfavourable-facts"
abbrev s264a_1_pun := "stgb.264a.1.1.punishment-for-capital-investment-fraud"
abbrev s264a_2 := "stgb.264a.2.1.shares-in-assets-managed-for-third-party-account"
abbrev s264a_3s1 := "stgb.264a.3.1.no-punishment-where-the-performance-is-prevented-voluntarily"
abbrev s264a_3s2 := "stgb.264a.3.2.no-punishment-where-the-performance-fails-and-the-offender-seriously-tries-to-prevent-it"
abbrev s265c_1 := "stgb.265c.1.1.athlete-or-coach-takes-an-advantage-for-influencing-a-competition"
abbrev s265c_2 := "stgb.265c.2.1.offering-an-advantage-to-an-athlete-or-coach"
abbrev s265c_3 := "stgb.265c.3.1.referee-takes-an-advantage-for-influencing-a-competition"
abbrev s265c_4 := "stgb.265c.4.1.offering-an-advantage-to-a-referee"
abbrev s265c_5_intro := "stgb.265c.5.1.sports-event-at-home-or-abroad"
abbrev s265c_5n1 := "stgb.265c.5.1.1.organised-by-or-recognised-by-a-sports-organisation"
abbrev s265c_5n2 := "stgb.265c.5.1.2.binding-rules-of-a-sports-organisation"
abbrev s265c_6s1 := "stgb.265c.6.1.coach-is-the-person-deciding-on-deployment-and-instruction"
abbrev s265c_6s2 := "stgb.265c.6.2.persons-with-essential-influence-are-equated-with-a-coach"
abbrev s265d_1 := "stgb.265d.1.1.athlete-or-coach-takes-an-advantage-for-influencing-a-professional-competition"
abbrev s265d_2 := "stgb.265d.2.1.offering-an-advantage-to-an-athlete-or-coach-in-professional-sport"
abbrev s265d_3 := "stgb.265d.3.1.referee-takes-an-advantage-in-professional-sport"
abbrev s265d_4 := "stgb.265d.4.1.offering-an-advantage-to-a-referee-in-professional-sport"
abbrev s265d_5_intro := "stgb.265d.5.1.sports-event-at-home-or-abroad-professional"
abbrev s265d_5n1 := "stgb.265d.5.1.1.organised-by-a-federation-or-international-organisation"
abbrev s265d_5n2 := "stgb.265d.5.1.2.binding-rules-of-a-sports-organisation-professional"
abbrev s265d_5n3 := "stgb.265d.5.1.3.mainly-participants-earning-considerable-income-from-sport"
abbrev s265d_6 := "stgb.265d.6.1.coach-definition-of-section-265c-applies"
abbrev s265e_s1 := "stgb.265e.1.punishment-in-especially-serious-cases-of-sports-betting-fraud"
abbrev s265e_s2 := "stgb.265e.2.especially-serious-case-as-a-rule"
abbrev s265e_n1 := "stgb.265e.2.1.advantage-of-great-extent"
abbrev s265e_n2 := "stgb.265e.2.2.commercial-or-as-member-of-a-gang"
abbrev s266b_1_card := "stgb.266b.1.1.possibility-granted-by-handing-over-a-cheque-card-or-credit-card"
abbrev s266b_1_misuse := "stgb.266b.1.1.misuse-of-that-possibility"
abbrev s266b_1_dam := "stgb.266b.1.1.thereby-damaging-the-issuer"
abbrev s266b_1_pun := "stgb.266b.1.1.punishment-for-misuse-of-cheque-and-credit-cards"
abbrev s266b_2 := "stgb.266b.2.1.section-248a-applies-accordingly"

/-- Strafrahmen in Monaten Freiheitsstrafe, gegebenenfalls mit Geldstrafe. -/
def threeYearsOrFine : Range := { maxMonths := 36, fineMaxRates := some 360 }
/-- § 264 Abs. 1. -/
def fiveYearsOrFine : Range := { maxMonths := 60, fineMaxRates := some 360 }
/-- § 265e: drei Monate bis fünf Jahre. -/
def threeMonthsToFive : Range := { minMonths := 3, maxMonths := 60 }
/-- § 264 Abs. 3 in Verbindung mit § 263 Abs. 5, minder schwerer Fall: sechs Monate bis fünf Jahre. -/
def sixMonthsToFive : Range := { minMonths := 6, maxMonths := 60 }
/-- § 264 Abs. 2 Satz 1: sechs Monate bis zehn Jahre. -/
def sixMonthsToTen : Range := { minMonths := 6, maxMonths := 120 }
/-- § 264 Abs. 3 in Verbindung mit § 263 Abs. 5: ein Jahr bis zehn Jahre. -/
def oneToTen : Range := { minMonths := 12, maxMonths := 120 }

structure Act where
  actor : String
  /-- Vorsatz hinsichtlich aller Merkmale der Tat. -/
  intent : Evidence := .unknown
  reckless : Evidence := .unknown
  aims : Evidence := .unknown
  begun : Evidence := .unknown
  completed : Evidence := .unknown
  -- § 264
  giver : Evidence := .unknown
  wrongInfo : Evidence := .unknown
  advantageous : Evidence := .unknown
  restricted : Evidence := .unknown
  usedContrary : Evidence := .unknown
  keepsUnaware : Evidence := .unknown
  certObtained : Evidence := .unknown
  certUsed : Evidence := .unknown
  federalMeans : Evidence := .unknown
  euMeans : Evidence := .unknown
  business : Evidence := .unknown
  publicEnterprise : Evidence := .unknown
  noConsideration : Evidence := .unknown
  promotesEconomy : Evidence := .unknown
  factDesignated : Evidence := .unknown
  factDependent : Evidence := .unknown
  grossSelfish : Evidence := .unknown
  forgedDocs : Evidence := .unknown
  largeScale : Evidence := .unknown
  officeAbuse : Evidence := .unknown
  officialHelp : Evidence := .unknown
  /-- Gesamtwürdigung: besonders schwerer Fall. -/
  severe : Evidence := .unknown
  gewerbs : Evidence := .unknown
  bande : Evidence := .unknown
  preventedSubsidy : Evidence := .unknown
  notGrantedAnyway : Evidence := .unknown
  endeavoured : Evidence := .unknown
  convicted : Evidence := .unknown
  sentenceMonths : Option Nat := none
  objectRelates : Evidence := .unknown
  -- § 264a
  sale : Evidence := .unknown
  raise : Evidence := .unknown
  inProspect : Evidence := .unknown
  relevantCirc : Evidence := .unknown
  largerCircle : Evidence := .unknown
  falseInfo : Evidence := .unknown
  concealed : Evidence := .unknown
  trustAssets : Evidence := .unknown
  preventedPerf : Evidence := .unknown
  notPerformedAnyway : Evidence := .unknown
  endeavouredPerf : Evidence := .unknown
  -- §§ 265c bis 265e
  athlete : Evidence := .unknown
  coachDecides : Evidence := .unknown
  coachEquated : Evidence := .unknown
  referee : Evidence := .unknown
  takes : Evidence := .unknown
  gives : Evidence := .unknown
  favours : Evidence := .unknown
  breaksRules : Evidence := .unknown
  bettingGain : Evidence := .unknown
  sportsEvent : Evidence := .unknown
  orgRecognised : Evidence := .unknown
  orgRules : Evidence := .unknown
  proOrganiser : Evidence := .unknown
  proIncome : Evidence := .unknown
  largeAdvantage : Evidence := .unknown
  -- § 266b
  card : Evidence := .unknown
  misuse : Evidence := .unknown
  damages : Evidence := .unknown
  /-- Geringer Schaden im Sinne des § 248a. -/
  lowValue : Evidence := .unknown
  applied : Evidence := .unknown
  publicInterest : Evidence := .unknown
  deriving Repr

private def f (label : String) (e : Evidence) (src : String) : Guard := Guard.fact label e [src]

def Act.vors (h : Act) (s : String) : Guard := f "Vorsatz" h.intent s
/-- Versuch: Tatentschluss, unmittelbares Ansetzen und festgestelltes Fehlen der Vollendung. -/
def Act.attemptOf (h : Act) (subject : Guard) (s : String) : Guard := .all [subject, h.vors s,
  f "Der Täter will die Tat begehen" h.aims s,
  f "Setzt nach seiner Vorstellung unmittelbar dazu an" h.begun s,
  .neg (f "Die Tat ist vollendet" h.completed s)]

-- § 264 Abs. 8 und 9
def Act.noCons (h : Act) (s : String) : Guard :=
  f "Die Leistung wird wenigstens zum Teil ohne marktmäßige Gegenleistung gewährt" h.noConsideration s
def Act.promo (h : Act) (s : String) : Guard :=
  f "Die Leistung soll der Förderung der Wirtschaft dienen" h.promotesEconomy s
def Act.pubFirm (h : Act) (s : String) : Guard := f "Öffentliches Unternehmen" h.publicEnterprise s
def Act.firm264 (h : Act) (s : String) : Guard := .any [f "Betrieb oder Unternehmen" h.business s, h.pubFirm s]
def Act.n1_8 (h : Act) (s : String) : Guard := .all [
  f "Leistung aus öffentlichen Mitteln nach Bundes- oder Landesrecht" h.federalMeans s,
  h.firm264 s, h.noCons s, h.promo s]
def Act.n2_8 (h : Act) (s : String) : Guard := .all [
  f "Leistung aus öffentlichen Mitteln nach dem Recht der Europäischen Union" h.euMeans s, h.noCons s]
def Act.subsidy (h : Act) (s : String) : Guard := .any [h.n1_8 s, h.n2_8 s]
def Act.n1_9 (h : Act) (s : String) : Guard :=
  f "Durch Gesetz oder auf Grund eines Gesetzes vom Subventionsgeber als subventionserheblich bezeichnet" h.factDesignated s
def Act.n2_9 (h : Act) (s : String) : Guard :=
  f "Von der Tatsache hängt die Bewilligung, Gewährung, Rückforderung, Weitergewährung oder das Belassen der Subvention gesetzlich oder nach dem Subventionsvertrag ab" h.factDependent s
def Act.relevant9 (h : Act) (s : String) : Guard := .any [h.n1_9 s, h.n2_9 s]

-- § 264 Abs. 1
def Act.giver264 (h : Act) (s : String) : Guard :=
  f "Subventionsgeber: zuständige Behörde oder in das Subventionsverfahren eingeschaltete Stelle oder Person" h.giver s
def Act.n1_264 (h : Act) (s : String) : Guard := .all [h.giver264 s, h.subsidy s, h.relevant9 s,
  f "Unrichtige oder unvollständige Angaben" h.wrongInfo s,
  f "Die Angaben sind für ihn oder den anderen vorteilhaft" h.advantageous s]
def Act.n2_264 (h : Act) (s : String) : Guard := .all [h.subsidy s,
  f "Gegenstand oder Geldleistung, deren Verwendung im Hinblick auf eine Subvention beschränkt ist" h.restricted s,
  f "Verwendet sie entgegen der Verwendungsbeschränkung" h.usedContrary s]
def Act.n3_264 (h : Act) (s : String) : Guard := .all [h.giver264 s, h.subsidy s, h.relevant9 s,
  f "Lässt den Subventionsgeber entgegen den Rechtsvorschriften über die Subventionsvergabe in Unkenntnis" h.keepsUnaware s]
def Act.n4_264 (h : Act) (s : String) : Guard := .all [h.subsidy s,
  f "Durch unrichtige oder unvollständige Angaben erlangte Bescheinigung über eine Subventionsberechtigung oder subventionserhebliche Tatsachen" h.certObtained s,
  f "Gebraucht sie in einem Subventionsverfahren" h.certUsed s]
def Act.abs1_264 (h : Act) (s : String) : Guard := .all [h.vors s,
  .any [h.n1_264 s, h.n2_264 s, h.n3_264 s, h.n4_264 s]]

-- § 264 Abs. 2 bis 5
def Act.severe264 (h : Act) (s : String) : Guard := .all [h.abs1_264 s, f "Besonders schwerer Fall" h.severe s]
def Act.n1_264_2 (h : Act) (s : String) : Guard := .all [
  .any [f "Aus grobem Eigennutz" h.grossSelfish s, f "Unter Verwendung nachgemachter oder verfälschter Belege" h.forgedDocs s],
  f "Erlangt eine nicht gerechtfertigte Subvention großen Ausmaßes" h.largeScale s]
def Act.n2_264_2 (h : Act) (s : String) : Guard :=
  f "Mißbraucht seine Befugnisse oder seine Stellung als Amtsträger oder Europäischer Amtsträger" h.officeAbuse s
def Act.n3_264_2 (h : Act) (s : String) : Guard :=
  f "Nutzt die Mithilfe eines Amtsträgers oder Europäischen Amtsträgers aus, der seine Befugnisse oder Stellung mißbraucht" h.officialHelp s
def Act.rule264 (h : Act) (s : String) : Guard := .all [h.abs1_264 s,
  .any [h.n1_264_2 s, h.n2_264_2 s, h.n3_264_2 s]]
/-- § 263 Abs. 5 entsprechend: gewerbsmäßig als Mitglied einer Bande (§§ 263 bis 264, 267 bis 269). -/
def Act.abs3_264 (h : Act) (s : String) : Guard := .all [h.abs1_264 s,
  f "Gewerbsmäßig" h.gewerbs s,
  f "Mitglied einer Bande, die sich zur fortgesetzten Begehung von Straftaten nach den §§ 263 bis 264 oder 267 bis 269 verbunden hat" h.bande s]
/-- Der Versuch ist nur in den Fällen des Absatzes 1 Nummer 2 strafbar. -/
def Act.att264 (h : Act) (s : String) : Guard := h.attemptOf (h.n2_264 s) s
def Act.abs5_264 (h : Act) (s : String) : Guard := .all [
  f "Leichtfertig" h.reckless s, .any [h.n1_264 s, h.n2_264 s, h.n3_264 s]]

-- § 264 Abs. 6, 7
def Act.reue264_1 (h : Act) (s : String) : Guard := .all [.any [h.abs1_264 s, h.abs5_264 s],
  f "Verhindert freiwillig, dass auf Grund der Tat die Subvention gewährt wird" h.preventedSubsidy s]
def Act.reue264_2 (h : Act) (s : String) : Guard := .all [.any [h.abs1_264 s, h.abs5_264 s],
  f "Die Subvention wird ohne Zutun des Täters nicht gewährt" h.notGrantedAnyway s,
  f "Bemüht sich freiwillig und ernsthaft, das Gewähren zu verhindern" h.endeavoured s]
def Act.may264_7 (h : Act) (s : String) : Guard := .all [
  f "Verurteilung wegen einer Straftat nach den Absätzen 1 bis 3" h.convicted s,
  .check "Freiheitsstrafe von mindestens einem Jahr" (match h.sentenceMonths with | some m => decide (12 ≤ m) | none => false)]
def Act.confiscate264 (h : Act) (s : String) : Guard := .all [.any [h.abs1_264 s, h.abs5_264 s],
  f "Gegenstand, auf den sich die Tat bezieht" h.objectRelates s]

-- § 264a
def Act.n1_264a (h : Act) (s : String) : Guard :=
  f "Vertrieb von Wertpapieren, Bezugsrechten oder Anteilen, die eine Beteiligung am Ergebnis eines Unternehmens gewähren sollen" h.sale s
def Act.n2_264a (h : Act) (s : String) : Guard :=
  f "Angebot, die Einlage auf solche Anteile zu erhöhen" h.raise s
def Act.conduct264a (h : Act) (s : String) : Guard := .all [
  f "In Prospekten oder in Darstellungen oder Übersichten über den Vermögensstand" h.inProspect s,
  f "Hinsichtlich der für die Entscheidung über den Erwerb oder die Erhöhung erheblichen Umstände" h.relevantCirc s,
  f "Gegenüber einem größeren Kreis von Personen" h.largerCircle s,
  .any [f "Macht unrichtige vorteilhafte Angaben" h.falseInfo s, f "Verschweigt nachteilige Tatsachen" h.concealed s]]
def Act.abs1_264a (h : Act) (s : String) : Guard := .all [h.vors s, .any [h.n1_264a s, h.n2_264a s], h.conduct264a s]
def Act.abs2_264a (h : Act) (s : String) : Guard := .all [h.abs1_264a s,
  f "Die Tat bezieht sich auf Anteile an einem Vermögen, das ein Unternehmen im eigenen Namen, jedoch für fremde Rechnung verwaltet" h.trustAssets s]
def Act.reue264a_1 (h : Act) (s : String) : Guard := .all [.any [h.abs1_264a s, h.abs2_264a s],
  f "Verhindert freiwillig, dass die durch den Erwerb oder die Erhöhung bedingte Leistung erbracht wird" h.preventedPerf s]
def Act.reue264a_2 (h : Act) (s : String) : Guard := .all [.any [h.abs1_264a s, h.abs2_264a s],
  f "Die Leistung wird ohne Zutun des Täters nicht erbracht" h.notPerformedAnyway s,
  f "Bemüht sich freiwillig und ernsthaft, das Erbringen der Leistung zu verhindern" h.endeavouredPerf s]

-- §§ 265c, 265d
def Act.coach1 (h : Act) (s : String) : Guard :=
  f "Trainer: entscheidet bei dem sportlichen Wettbewerb über Einsatz und Anleitung von Sportlern" h.coachDecides s
def Act.coach2 (h : Act) (s : String) : Guard :=
  f "Person mit wesentlichem Einfluss auf Einsatz oder Anleitung von Sportlern aufgrund ihrer beruflichen oder wirtschaftlichen Stellung" h.coachEquated s
def Act.coach265 (h : Act) (s : String) : Guard := .any [h.coach1 s, h.coach2 s]
def Act.player (h : Act) (s : String) : Guard := .any [f "Sportler" h.athlete s, h.coach265 s]
def Act.official (h : Act) (s : String) : Guard := f "Schieds-, Wertungs- oder Kampfrichter" h.referee s
def Act.taking (h : Act) (s : String) : Guard :=
  f "Fordert einen Vorteil als Gegenleistung, lässt ihn sich versprechen oder nimmt ihn an" h.takes s
def Act.giving (h : Act) (s : String) : Guard :=
  f "Bietet einen Vorteil als Gegenleistung an, verspricht oder gewährt ihn" h.gives s
def Act.favour (h : Act) (s : String) : Guard :=
  f "Beeinflussung von Verlauf oder Ergebnis zugunsten des Wettbewerbsgegners" h.favours s
def Act.breach (h : Act) (s : String) : Guard :=
  f "Beeinflussung von Verlauf oder Ergebnis in regelwidriger Weise" h.breaksRules s
def Act.bet265 (h : Act) (s : String) : Guard :=
  f "Infolgedessen wird ein rechtswidriger Vermögensvorteil durch eine auf den Wettbewerb bezogene öffentliche Sportwette erlangt" h.bettingGain s
def Act.sportsEv (h : Act) (s : String) : Guard := f "Sportveranstaltung im Inland oder im Ausland" h.sportsEvent s
def Act.n1_265c5 (h : Act) (s : String) : Guard :=
  f "Von einer nationalen oder internationalen Sportorganisation oder in deren Auftrag oder mit deren Anerkennung organisiert" h.orgRecognised s
def Act.rules265 (h : Act) (s : String) : Guard :=
  f "Es sind Regeln einzuhalten, die eine Sportorganisation mit verpflichtender Wirkung für ihre Mitgliedsorganisationen verabschiedet hat" h.orgRules s
def Act.n1_265d5 (h : Act) (s : String) : Guard :=
  f "Von einem Sportbundesverband oder einer internationalen Sportorganisation veranstaltet oder in deren Auftrag oder mit deren Anerkennung organisiert" h.proOrganiser s
def Act.n3_265d5 (h : Act) (s : String) : Guard :=
  f "Es nehmen überwiegend Sportler teil, die durch ihre sportliche Betätigung unmittelbar oder mittelbar Einnahmen von erheblichem Umfang erzielen" h.proIncome s
def Act.comp265c (h : Act) (s : String) : Guard := .all [h.sportsEv s, h.n1_265c5 s, h.rules265 s]
def Act.comp265d (h : Act) (s : String) : Guard := .all [h.sportsEv s, h.n1_265d5 s, h.rules265 s, h.n3_265d5 s]
def Act.abs1_265c (h : Act) (s : String) : Guard := .all [h.vors s, h.player s, h.taking s, h.favour s, h.comp265c s, h.bet265 s]
def Act.abs2_265c (h : Act) (s : String) : Guard := .all [h.vors s, h.player s, h.giving s, h.favour s, h.comp265c s, h.bet265 s]
def Act.abs3_265c (h : Act) (s : String) : Guard := .all [h.vors s, h.official s, h.taking s, h.breach s, h.comp265c s, h.bet265 s]
def Act.abs4_265c (h : Act) (s : String) : Guard := .all [h.vors s, h.official s, h.giving s, h.breach s, h.comp265c s, h.bet265 s]
def Act.abs1_265d (h : Act) (s : String) : Guard := .all [h.vors s, h.player s, h.taking s, h.favour s, h.comp265d s]
def Act.abs2_265d (h : Act) (s : String) : Guard := .all [h.vors s, h.player s, h.giving s, h.favour s, h.comp265d s]
def Act.abs3_265d (h : Act) (s : String) : Guard := .all [h.vors s, h.official s, h.taking s, h.breach s, h.comp265d s]
def Act.abs4_265d (h : Act) (s : String) : Guard := .all [h.vors s, h.official s, h.giving s, h.breach s, h.comp265d s]

-- § 265e
def Act.offence265 (h : Act) (s : String) : Guard := .any [h.abs1_265c s, h.abs2_265c s, h.abs3_265c s, h.abs4_265c s,
  h.abs1_265d s, h.abs2_265d s, h.abs3_265d s, h.abs4_265d s]
def Act.sev265e (h : Act) (s : String) : Guard := .all [h.offence265 s, f "Besonders schwerer Fall" h.severe s]
def Act.n1_265e (h : Act) (s : String) : Guard := f "Die Tat bezieht sich auf einen Vorteil großen Ausmaßes" h.largeAdvantage s
def Act.n2_265e (h : Act) (s : String) : Guard := .any [f "Der Täter handelt gewerbsmäßig" h.gewerbs s,
  f "Mitglied einer Bande, die sich zur fortgesetzten Begehung solcher Taten verbunden hat" h.bande s]
def Act.rule265e (h : Act) (s : String) : Guard := .all [h.offence265 s, .any [h.n1_265e s, h.n2_265e s]]

-- § 266b
def Act.card266b (h : Act) (s : String) : Guard :=
  f "Durch Überlassung einer Scheckkarte oder Kreditkarte eingeräumte Möglichkeit, den Aussteller zu einer Zahlung zu veranlassen" h.card s
def Act.misuse266b (h : Act) (s : String) : Guard := f "Mißbraucht diese Möglichkeit" h.misuse s
def Act.dam266b (h : Act) (s : String) : Guard := f "Schädigt den Aussteller dadurch" h.damages s
def Act.abs1_266b (h : Act) (s : String) : Guard := .all [h.vors s, h.card266b s, h.misuse266b s, h.dam266b s]
/-- § 248a entsprechend: bei geringem Schaden nur auf Antrag oder bei besonderem öffentlichem Interesse. -/
def Act.abs2_266b (h : Act) (s : String) : Guard := .all [h.abs1_266b s,
  f "Geringer Schaden (§ 248a)" h.lowValue s,
  .any [f "Strafantrag liegt vor" h.applied s,
        f "Die Strafverfolgungsbehörde hält wegen des besonderen öffentlichen Interesses ein Einschreiten von Amts wegen für geboten" h.publicInterest s]]

def Act.findings (h : Act) : List (Branch String) :=
  let b := fun (id src : String) (out : String) (g : Guard) => (⟨id, [src], h.actor, out, g, none⟩ : Branch String)
  let t := fun (name : String) (r : Range) => s!"{name}: {r.text}"
  [b "stgb-264-1-pun" s264_1_pun (t "Subventionsbetrug" fiveYearsOrFine) (h.abs1_264 s264_1_pun),
   b "stgb-264-1n1" s264_1n1 ("Unrichtige oder unvollständige vorteilhafte Angaben gegenüber dem Subventionsgeber") (h.n1_264 s264_1n1),
   b "stgb-264-1n2" s264_1n2 ("Verwendung entgegen einer Verwendungsbeschränkung") (h.n2_264 s264_1n2),
   b "stgb-264-1n3" s264_1n3 ("Subventionsgeber über erhebliche Tatsachen in Unkenntnis gelassen") (h.n3_264 s264_1n3),
   b "stgb-264-1n4" s264_1n4 ("Gebrauch einer erschlichenen Bescheinigung") (h.n4_264 s264_1n4),
   b "stgb-264-2s1" s264_2s1 (t "Besonders schwerer Fall des Subventionsbetrugs" sixMonthsToTen) (h.severe264 s264_2s1),
   b "stgb-264-2s2" s264_2s2 ("Regelbeispiel eines besonders schweren Falls") (h.rule264 s264_2s2),
   b "stgb-264-2n1" s264_2n1 ("Grober Eigennutz oder gefälschte Belege bei einer Subvention großen Ausmaßes") (h.n1_264_2 s264_2n1),
   b "stgb-264-2n2" s264_2n2 ("Mißbrauch von Befugnissen oder Stellung als Amtsträger") (h.n2_264_2 s264_2n2),
   b "stgb-264-2n3" s264_2n3 ("Ausnutzen der Mithilfe eines mißbrauchenden Amtsträgers") (h.n3_264_2 s264_2n3),
   b "stgb-264-3" s264_3 (s!"Subventionsbetrug als Bandenmitglied gewerbsmäßig: {oneToTen.text}; in minder schweren Fällen {sixMonthsToFive.text}") (h.abs3_264 s264_3),
   b "stgb-264-4" s264_4 ("Versuch der zweckwidrigen Verwendung ist strafbar") (h.att264 s264_4),
   b "stgb-264-5" s264_5 (t "Leichtfertiger Subventionsbetrug" threeYearsOrFine) (h.abs5_264 s264_5),
   b "stgb-264-6s1" s264_6s1 ("Der Täter wird wegen tätiger Reue nicht bestraft") (h.reue264_1 s264_6s1),
   b "stgb-264-6s2" s264_6s2 ("Der Täter wird bei ernsthaftem Bemühen straflos") (h.reue264_2 s264_6s2),
   b "stgb-264-7s1" s264_7s1 ("Das Gericht kann Amtsfähigkeit und Wählbarkeit aberkennen (Ermessen; hier nur die Voraussetzungen)") (h.may264_7 s264_7s1),
   b "stgb-264-7s2" s264_7s2 ("Gegenstände, auf die sich die Tat bezieht, können eingezogen werden (Ermessen; hier nur die Voraussetzungen)") (h.confiscate264 s264_7s2),
   b "stgb-264-8-intro" s264_8_intro ("Subvention im Sinne des § 264") (h.subsidy s264_8_intro),
   b "stgb-264-8n1" s264_8n1 ("Leistung aus öffentlichen Mitteln nach Bundes- oder Landesrecht an Betriebe oder Unternehmen") (h.n1_8 s264_8n1),
   b "stgb-264-8n1a" s264_8n1a ("Wenigstens zum Teil ohne marktmäßige Gegenleistung gewährt") (h.noCons s264_8n1a),
   b "stgb-264-8n1b" s264_8n1b ("Soll der Förderung der Wirtschaft dienen") (h.promo s264_8n1b),
   b "stgb-264-8n2" s264_8n2 ("Leistung aus öffentlichen Mitteln nach dem Recht der Europäischen Union") (h.n2_8 s264_8n2),
   b "stgb-264-8s2" s264_8s2 ("Auch das öffentliche Unternehmen ist Betrieb oder Unternehmen") (h.pubFirm s264_8s2),
   b "stgb-264-9-intro" s264_9_intro ("Subventionserhebliche Tatsache") (h.relevant9 s264_9_intro),
   b "stgb-264-9n1" s264_9n1 ("Durch Gesetz als subventionserheblich bezeichnet") (h.n1_9 s264_9n1),
   b "stgb-264-9n2" s264_9n2 ("Tatsache, von der die Subvention gesetzlich oder vertraglich abhängt") (h.n2_9 s264_9n2),
   b "stgb-264a-1n1" s264a_1n1 ("Vertrieb von Wertpapieren, Bezugsrechten oder Ergebnisanteilen") (h.n1_264a s264a_1n1),
   b "stgb-264a-1n2" s264a_1n2 ("Angebot, die Einlage auf solche Anteile zu erhöhen") (h.n2_264a s264a_1n2),
   b "stgb-264a-1-act" s264a_1_act ("Unrichtige vorteilhafte Angaben oder Verschweigen nachteiliger Tatsachen gegenüber einem größeren Kreis") (h.conduct264a s264a_1_act),
   b "stgb-264a-1-pun" s264a_1_pun (t "Kapitalanlagebetrug" threeYearsOrFine) (h.abs1_264a s264a_1_pun),
   b "stgb-264a-2" s264a_2 (t "Kapitalanlagebetrug bei Anteilen an fremdem Vermögen" threeYearsOrFine) (h.abs2_264a s264a_2),
   b "stgb-264a-3s1" s264a_3s1 ("Der Täter wird wegen tätiger Reue nicht bestraft") (h.reue264a_1 s264a_3s1),
   b "stgb-264a-3s2" s264a_3s2 ("Der Täter wird bei ernsthaftem Bemühen straflos") (h.reue264a_2 s264a_3s2),
   b "stgb-265c-1" s265c_1 (t "Sportwettbetrug durch Sportler oder Trainer (Vorteil gefordert oder angenommen)" threeYearsOrFine) (h.abs1_265c s265c_1),
   b "stgb-265c-2" s265c_2 (t "Sportwettbetrug durch Vorteilsgewährung an Sportler oder Trainer" threeYearsOrFine) (h.abs2_265c s265c_2),
   b "stgb-265c-3" s265c_3 (t "Sportwettbetrug durch Schieds-, Wertungs- oder Kampfrichter" threeYearsOrFine) (h.abs3_265c s265c_3),
   b "stgb-265c-4" s265c_4 (t "Sportwettbetrug durch Vorteilsgewährung an Schieds-, Wertungs- oder Kampfrichter" threeYearsOrFine) (h.abs4_265c s265c_4),
   b "stgb-265c-5-intro" s265c_5_intro ("Sportveranstaltung im Inland oder Ausland") (h.sportsEv s265c_5_intro),
   b "stgb-265c-5n1" s265c_5n1 ("Von einer Sportorganisation oder in deren Auftrag oder mit deren Anerkennung organisiert") (h.n1_265c5 s265c_5n1),
   b "stgb-265c-5n2" s265c_5n2 ("Verbindliche Regeln einer Sportorganisation sind einzuhalten") (h.rules265 s265c_5n2),
   b "stgb-265c-6s1" s265c_6s1 ("Trainer: entscheidet über Einsatz und Anleitung von Sportlern") (h.coach1 s265c_6s1),
   b "stgb-265c-6s2" s265c_6s2 ("Personen mit wesentlichem Einfluss stehen dem Trainer gleich") (h.coach2 s265c_6s2),
   b "stgb-265d-1" s265d_1 (t "Manipulation berufssportlicher Wettbewerbe durch Sportler oder Trainer" threeYearsOrFine) (h.abs1_265d s265d_1),
   b "stgb-265d-2" s265d_2 (t "Manipulation berufssportlicher Wettbewerbe durch Vorteilsgewährung an Sportler oder Trainer" threeYearsOrFine) (h.abs2_265d s265d_2),
   b "stgb-265d-3" s265d_3 (t "Manipulation berufssportlicher Wettbewerbe durch Schieds-, Wertungs- oder Kampfrichter" threeYearsOrFine) (h.abs3_265d s265d_3),
   b "stgb-265d-4" s265d_4 (t "Manipulation berufssportlicher Wettbewerbe durch Vorteilsgewährung an Schieds-, Wertungs- oder Kampfrichter" threeYearsOrFine) (h.abs4_265d s265d_4),
   b "stgb-265d-5-intro" s265d_5_intro ("Sportveranstaltung im Inland oder Ausland") (h.sportsEv s265d_5_intro),
   b "stgb-265d-5n1" s265d_5n1 ("Von einem Sportbundesverband oder einer internationalen Sportorganisation veranstaltet oder anerkannt") (h.n1_265d5 s265d_5n1),
   b "stgb-265d-5n2" s265d_5n2 ("Verbindliche Regeln einer Sportorganisation sind einzuhalten") (h.rules265 s265d_5n2),
   b "stgb-265d-5n3" s265d_5n3 ("Überwiegend Sportler mit erheblichen Einnahmen aus dem Sport") (h.n3_265d5 s265d_5n3),
   b "stgb-265d-6" s265d_6 ("Trainer im Sinne des § 265c Abs. 6") (h.coach265 s265d_6),
   b "stgb-265e-s1" s265e_s1 (t "Besonders schwerer Fall des Sportwettbetrugs oder der Manipulation" threeMonthsToFive) (h.sev265e s265e_s1),
   b "stgb-265e-s2" s265e_s2 ("Regelbeispiel eines besonders schweren Falls") (h.rule265e s265e_s2),
   b "stgb-265e-n1" s265e_n1 ("Vorteil großen Ausmaßes") (h.n1_265e s265e_n1),
   b "stgb-265e-n2" s265e_n2 ("Gewerbsmäßig oder als Bandenmitglied") (h.n2_265e s265e_n2),
   b "stgb-266b-1-card" s266b_1_card ("Durch Überlassung einer Scheck- oder Kreditkarte eingeräumte Möglichkeit, den Aussteller zur Zahlung zu veranlassen") (h.card266b s266b_1_card),
   b "stgb-266b-1-misuse" s266b_1_misuse ("Mißbrauch dieser Möglichkeit") (h.misuse266b s266b_1_misuse),
   b "stgb-266b-1-dam" s266b_1_dam ("Schädigung des Ausstellers") (h.dam266b s266b_1_dam),
   b "stgb-266b-1-pun" s266b_1_pun (t "Mißbrauch von Scheck- und Kreditkarten" threeYearsOrFine) (h.abs1_266b s266b_1_pun),
   b "stgb-266b-2" s266b_2 ("Bei geringem Schaden nur auf Antrag oder bei besonderem öffentlichem Interesse verfolgbar") (h.abs2_266b s266b_2)]

namespace Examples

def base : Act := { actor := "Anna Meier" }
/-- Unrichtige vorteilhafte Angaben gegenüber dem Subventionsgeber über eine durch Gesetz bezeichnete Tatsache. -/
def sub : Act := { base with
    intent := .yes, reckless := .no, aims := .yes, begun := .yes, completed := .yes,
    giver := .yes, federalMeans := .yes, euMeans := .no, business := .yes, publicEnterprise := .no,
    noConsideration := .yes, promotesEconomy := .yes, factDesignated := .yes, factDependent := .no,
    wrongInfo := .yes, advantageous := .yes, restricted := .no, usedContrary := .no, keepsUnaware := .no,
    certObtained := .no, certUsed := .no }
def restr : Act := { sub with wrongInfo := .no, restricted := .yes, usedContrary := .yes }
def unaware : Act := { sub with wrongInfo := .no, keepsUnaware := .yes }
def cert : Act := { sub with wrongInfo := .no, certObtained := .yes, certUsed := .yes }
def severeSub : Act := { sub with
    severe := .yes, grossSelfish := .yes, forgedDocs := .no, largeScale := .yes,
    officeAbuse := .yes, officialHelp := .yes }
def gangSub : Act := { sub with gewerbs := .yes, bande := .yes }
def recklessSub : Act := { sub with intent := .no, reckless := .yes }
def reueSub : Act := { sub with preventedSubsidy := .yes, notGrantedAnyway := .no, endeavoured := .no }
def reueSub2 : Act := { sub with preventedSubsidy := .no, notGrantedAnyway := .yes, endeavoured := .yes }
def sentenced : Act := { sub with sentenceMonths := some 18, convicted := .yes, objectRelates := .yes }

def inv : Act := { base with
    intent := .yes, sale := .yes, raise := .no, inProspect := .yes, relevantCirc := .yes,
    largerCircle := .yes, falseInfo := .yes, concealed := .no, trustAssets := .no, preventedPerf := .no,
    notPerformedAnyway := .no, endeavouredPerf := .no }

def sport : Act := { base with
    intent := .yes, athlete := .yes, coachDecides := .no, coachEquated := .no,
    referee := .no, takes := .yes, gives := .no, favours := .yes, breaksRules := .no, bettingGain := .yes,
    sportsEvent := .yes, orgRecognised := .yes, orgRules := .yes, proOrganiser := .yes, proIncome := .yes,
    severe := .no, largeAdvantage := .no, gewerbs := .no, bande := .no }
def giverSport : Act := { sport with takes := .no, gives := .yes }
def refSport : Act := { sport with athlete := .no, referee := .yes, favours := .no, breaksRules := .yes }
def refGive : Act := { refSport with takes := .no, gives := .yes }
def coachSport : Act := { sport with athlete := .no, coachDecides := .yes }
def coachEq : Act := { sport with athlete := .no, coachEquated := .yes }
def severeSport : Act := { sport with severe := .yes, largeAdvantage := .yes, gewerbs := .yes }

def cardAct : Act := { base with
    intent := .yes, card := .yes, misuse := .yes, damages := .yes,
    lowValue := .no, applied := .no, publicInterest := .no }
def lowCard : Act := { cardAct with lowValue := .yes, applied := .yes }

theorem subsidy_fraud_needs_the_subsidy_the_relevant_fact_and_the_false_or_unlawful_conduct :
    (sub.abs1_264 s264_1_pun).established ∧
    (sub.n1_264 s264_1n1).established ∧
    (sub.subsidy s264_8_intro).established ∧
    (sub.n1_8 s264_8n1).established ∧
    (sub.noCons s264_8n1a).established ∧
    (sub.promo s264_8n1b).established ∧
    (sub.n1_9 s264_9n1).established ∧
    (({ sub with intent := .no } : Act).abs1_264 s264_1_pun).established == false ∧
    (({ sub with intent := .unknown } : Act).abs1_264 s264_1_pun).established == false ∧
    (({ sub with giver := .no } : Act).n1_264 s264_1n1).established == false ∧
    (({ sub with wrongInfo := .no } : Act).n1_264 s264_1n1).established == false ∧
    (({ sub with advantageous := .unknown } : Act).n1_264 s264_1n1).established == false ∧
    (({ sub with factDesignated := .no } : Act).n1_264 s264_1n1).established == false ∧
    (({ sub with factDesignated := .no, factDependent := .yes } : Act).n2_9 s264_9n2).established ∧
    (({ sub with factDesignated := .no, factDependent := .yes } : Act).n1_264 s264_1n1).established ∧
    (({ sub with promotesEconomy := .no } : Act).n1_8 s264_8n1).established == false ∧
    (({ sub with noConsideration := .no } : Act).subsidy s264_8_intro).established == false ∧
    (({ sub with business := .no } : Act).n1_8 s264_8n1).established == false ∧
    (({ sub with business := .no, publicEnterprise := .yes } : Act).pubFirm s264_8s2).established ∧
    (({ sub with business := .no, publicEnterprise := .yes } : Act).n1_8 s264_8n1).established ∧
    (({ sub with federalMeans := .no, euMeans := .yes } : Act).n2_8 s264_8n2).established ∧
    (({ sub with federalMeans := .no } : Act).subsidy s264_8_intro).established == false ∧
    (restr.n2_264 s264_1n2).established ∧
    (({ restr with usedContrary := .no } : Act).n2_264 s264_1n2).established == false ∧
    (unaware.n3_264 s264_1n3).established ∧
    (({ unaware with giver := .no } : Act).n3_264 s264_1n3).established == false ∧
    (cert.n4_264 s264_1n4).established ∧
    (({ cert with certUsed := .no } : Act).n4_264 s264_1n4).established == false := by
  decide +kernel

theorem especially_serious_gang_attempt_and_reckless_cases_need_their_own_features :
    (severeSub.severe264 s264_2s1).established ∧
    (({ severeSub with severe := .no } : Act).severe264 s264_2s1).established == false ∧
    (severeSub.rule264 s264_2s2).established ∧
    (({ sub with grossSelfish := .yes, largeScale := .yes } : Act).n1_264_2 s264_2n1).established ∧
    (({ sub with grossSelfish := .no, forgedDocs := .yes, largeScale := .yes } : Act).n1_264_2 s264_2n1).established ∧
    (({ sub with grossSelfish := .yes, largeScale := .no } : Act).n1_264_2 s264_2n1).established == false ∧
    (({ sub with officeAbuse := .yes } : Act).rule264 s264_2s2).established ∧
    (({ sub with officialHelp := .yes } : Act).n3_264_2 s264_2n3).established ∧
    (({ severeSub with intent := .no } : Act).rule264 s264_2s2).established == false ∧
    (sub.rule264 s264_2s2).established == false ∧
    (gangSub.abs3_264 s264_3).established ∧
    (({ gangSub with gewerbs := .no } : Act).abs3_264 s264_3).established == false ∧
    (({ gangSub with bande := .unknown } : Act).abs3_264 s264_3).established == false ∧
    oneToTen.valid ∧ sixMonthsToFive.valid ∧ sixMonthsToTen.valid ∧
    (restr.att264 s264_4).established == false ∧
    (({ restr with completed := .no } : Act).att264 s264_4).established ∧
    (({ restr with completed := .no, aims := .no } : Act).att264 s264_4).established == false ∧
    (({ restr with completed := .no, usedContrary := .no } : Act).att264 s264_4).established == false ∧
    (({ sub with completed := .no } : Act).att264 s264_4).established == false ∧
    (recklessSub.abs5_264 s264_5).established ∧
    (recklessSub.abs1_264 s264_1_pun).established == false ∧
    (({ recklessSub with reckless := .no } : Act).abs5_264 s264_5).established == false ∧
    (({ cert with intent := .no, reckless := .yes } : Act).abs5_264 s264_5).established == false ∧
    (({ restr with intent := .no, reckless := .yes } : Act).abs5_264 s264_5).established := by
  decide +kernel

theorem voluntary_prevention_and_the_discretionary_consequences_need_their_preconditions :
    (reueSub.reue264_1 s264_6s1).established ∧
    (({ reueSub with preventedSubsidy := .no } : Act).reue264_1 s264_6s1).established == false ∧
    (({ reueSub with preventedSubsidy := .unknown } : Act).reue264_1 s264_6s1).established == false ∧
    (({ reueSub with wrongInfo := .no } : Act).reue264_1 s264_6s1).established == false ∧
    (({ recklessSub with preventedSubsidy := .yes } : Act).reue264_1 s264_6s1).established ∧
    (reueSub2.reue264_2 s264_6s2).established ∧
    (({ reueSub2 with endeavoured := .no } : Act).reue264_2 s264_6s2).established == false ∧
    (({ reueSub2 with notGrantedAnyway := .no } : Act).reue264_2 s264_6s2).established == false ∧
    (sentenced.may264_7 s264_7s1).established ∧
    (({ sentenced with sentenceMonths := some 11 } : Act).may264_7 s264_7s1).established == false ∧
    (({ sentenced with sentenceMonths := some 12 } : Act).may264_7 s264_7s1).established ∧
    (({ sentenced with sentenceMonths := none } : Act).may264_7 s264_7s1).established == false ∧
    (({ sentenced with convicted := .no } : Act).may264_7 s264_7s1).established == false ∧
    (sentenced.confiscate264 s264_7s2).established ∧
    (({ sentenced with objectRelates := .no } : Act).confiscate264 s264_7s2).established == false ∧
    (({ sentenced with wrongInfo := .no } : Act).confiscate264 s264_7s2).established == false := by
  decide +kernel

theorem capital_investment_fraud_needs_the_distribution_the_prospectus_and_a_wider_circle :
    (inv.abs1_264a s264a_1_pun).established ∧
    (inv.n1_264a s264a_1n1).established ∧
    (inv.conduct264a s264a_1_act).established ∧
    (({ inv with sale := .no, raise := .yes } : Act).n2_264a s264a_1n2).established ∧
    (({ inv with sale := .no, raise := .yes } : Act).abs1_264a s264a_1_pun).established ∧
    (({ inv with sale := .no } : Act).abs1_264a s264a_1_pun).established == false ∧
    (({ inv with intent := .no } : Act).abs1_264a s264a_1_pun).established == false ∧
    (({ inv with inProspect := .no } : Act).abs1_264a s264a_1_pun).established == false ∧
    (({ inv with largerCircle := .no } : Act).abs1_264a s264a_1_pun).established == false ∧
    (({ inv with relevantCirc := .unknown } : Act).abs1_264a s264a_1_pun).established == false ∧
    (({ inv with falseInfo := .no, concealed := .yes } : Act).conduct264a s264a_1_act).established ∧
    (({ inv with falseInfo := .no } : Act).conduct264a s264a_1_act).established == false ∧
    (({ inv with trustAssets := .yes } : Act).abs2_264a s264a_2).established ∧
    (inv.abs2_264a s264a_2).established == false ∧
    (({ inv with trustAssets := .yes, preventedPerf := .yes } : Act).reue264a_1 s264a_3s1).established ∧
    (({ inv with preventedPerf := .yes } : Act).reue264a_1 s264a_3s1).established ∧
    (inv.reue264a_1 s264a_3s1).established == false ∧
    (({ inv with notPerformedAnyway := .yes, endeavouredPerf := .yes } : Act).reue264a_2 s264a_3s2).established ∧
    (({ inv with notPerformedAnyway := .yes, endeavouredPerf := .no } : Act).reue264a_2 s264a_3s2).established == false := by
  decide +kernel

theorem sports_betting_fraud_and_the_manipulation_of_professional_sport_need_the_player_the_deal_and_the_competition :
    (sport.abs1_265c s265c_1).established ∧
    (sport.abs1_265d s265d_1).established ∧
    (sport.comp265c s265c_5_intro).established ∧
    (sport.n1_265c5 s265c_5n1).established ∧
    (sport.rules265 s265c_5n2).established ∧
    (sport.n3_265d5 s265d_5n3).established ∧
    (({ sport with bettingGain := .no } : Act).abs1_265c s265c_1).established == false ∧
    (({ sport with bettingGain := .no } : Act).abs1_265d s265d_1).established ∧
    (({ sport with orgRecognised := .no } : Act).abs1_265c s265c_1).established == false ∧
    (({ sport with proIncome := .no } : Act).abs1_265d s265d_1).established == false ∧
    (({ sport with proIncome := .no } : Act).abs1_265c s265c_1).established ∧
    (({ sport with favours := .no } : Act).abs1_265c s265c_1).established == false ∧
    (({ sport with takes := .unknown } : Act).abs1_265c s265c_1).established == false ∧
    (({ sport with intent := .no } : Act).abs1_265c s265c_1).established == false ∧
    (({ sport with athlete := .no } : Act).abs1_265c s265c_1).established == false ∧
    (coachSport.abs1_265c s265c_1).established ∧
    (coachSport.coach1 s265c_6s1).established ∧
    (coachEq.coach2 s265c_6s2).established ∧
    (coachEq.coach265 s265d_6).established ∧
    (({ coachEq with coachEquated := .no } : Act).abs1_265c s265c_1).established == false ∧
    (giverSport.abs2_265c s265c_2).established ∧
    (giverSport.abs1_265c s265c_1).established == false ∧
    (({ giverSport with gives := .no } : Act).abs2_265c s265c_2).established == false ∧
    (refSport.abs3_265c s265c_3).established ∧
    (refSport.abs3_265d s265d_3).established ∧
    (({ refSport with breaksRules := .no } : Act).abs3_265c s265c_3).established == false ∧
    (({ refSport with referee := .no } : Act).abs3_265c s265c_3).established == false ∧
    (refGive.abs4_265c s265c_4).established ∧
    (refGive.abs4_265d s265d_4).established ∧
    (({ refGive with bettingGain := .no } : Act).abs4_265c s265c_4).established == false := by
  decide +kernel

theorem especially_serious_sports_cases_and_card_misuse_need_their_features_and_a_complaint_for_small_damage :
    (severeSport.sev265e s265e_s1).established ∧
    (({ severeSport with severe := .no } : Act).sev265e s265e_s1).established == false ∧
    (({ severeSport with takes := .no } : Act).sev265e s265e_s1).established == false ∧
    (severeSport.rule265e s265e_s2).established ∧
    (severeSport.n1_265e s265e_n1).established ∧
    (severeSport.n2_265e s265e_n2).established ∧
    (({ severeSport with largeAdvantage := .no, gewerbs := .no } : Act).rule265e s265e_s2).established == false ∧
    (({ severeSport with largeAdvantage := .no, gewerbs := .no, bande := .yes } : Act).rule265e s265e_s2).established ∧
    (({ severeSport with intent := .unknown } : Act).rule265e s265e_s2).established == false ∧
    (cardAct.abs1_266b s266b_1_pun).established ∧
    (cardAct.card266b s266b_1_card).established ∧
    (cardAct.misuse266b s266b_1_misuse).established ∧
    (cardAct.dam266b s266b_1_dam).established ∧
    (({ cardAct with damages := .no } : Act).abs1_266b s266b_1_pun).established == false ∧
    (({ cardAct with misuse := .unknown } : Act).abs1_266b s266b_1_pun).established == false ∧
    (({ cardAct with card := .no } : Act).abs1_266b s266b_1_pun).established == false ∧
    (({ cardAct with intent := .no } : Act).abs1_266b s266b_1_pun).established == false ∧
    (lowCard.abs2_266b s266b_2).established ∧
    (({ lowCard with applied := .no, publicInterest := .yes } : Act).abs2_266b s266b_2).established ∧
    (({ lowCard with applied := .no } : Act).abs2_266b s266b_2).established == false ∧
    (cardAct.abs2_266b s266b_2).established == false := by
  decide +kernel


private def demo (id description : String) (h : Act) : PackageCase :=
  ⟨"stgb-" ++ id, description, h.findings, none, [],
    ["Vorsatz und die jeweils geprüften Merkmale (Subvention, Täuschung, Prospekt, Sportwettbewerb, Karte, Schaden, Reue, Strafantrag) sind festgestellt."]⟩

def cases : List PackageCase := [
  demo "264-false-statements" "Ein Antragsteller macht dem Subventionsgeber über eine gesetzlich als erheblich bezeichnete Tatsache unrichtige vorteilhafte Angaben." sub,
  demo "264-eu-funds" "Die Leistung stammt aus öffentlichen Mitteln nach dem Recht der Europäischen Union." { sub with federalMeans := .no, euMeans := .yes },
  demo "264-public-enterprise" "Die Leistung geht an ein öffentliches Unternehmen." { sub with business := .no, publicEnterprise := .yes },
  demo "264-fact-by-agreement" "Die Tatsache ist erheblich, weil die Subvention nach dem Subventionsvertrag von ihr abhängt." { sub with factDesignated := .no, factDependent := .yes },
  demo "264-no-relevant-fact" "Die Tatsache ist weder bezeichnet noch maßgeblich für die Subvention." { sub with factDesignated := .no },
  demo "264-no-economic-promotion" "Die Leistung soll nicht der Förderung der Wirtschaft dienen." { sub with promotesEconomy := .no },
  demo "264-with-consideration" "Die Leistung wird nur gegen marktmäßige Gegenleistung gewährt." { sub with noConsideration := .no },
  demo "264-no-intent" "Der Täter handelt ohne Vorsatz." { sub with intent := .no },
  demo "264-true-statements" "Die Angaben sind richtig und vollständig." { sub with wrongInfo := .no },
  demo "264-no-advantage" "Die Angaben sind nicht vorteilhaft." { sub with advantageous := .no },
  demo "264-open-giver" "Ob die Stelle Subventionsgeber ist, ist offen." { sub with giver := .unknown },
  demo "264-restricted-use" "Ein gebundener Geldbetrag wird entgegen der Verwendungsbeschränkung verwendet." restr,
  demo "264-restricted-use-attempt" "Der Täter setzt zur zweckwidrigen Verwendung an, ohne sie zu vollenden." { restr with completed := .no },
  demo "264-attempt-without-aim" "Der Täter wollte die zweckwidrige Verwendung nicht." { restr with completed := .no, aims := .no },
  demo "264-attempt-of-false-statements" "Der Versuch falscher Angaben ist nicht strafbar." { sub with completed := .no },
  demo "264-restricted-use-compliant" "Der Geldbetrag wird bestimmungsgemäß verwendet." { restr with usedContrary := .no },
  demo "264-leaving-unaware" "Der Täter lässt den Subventionsgeber entgegen den Rechtsvorschriften in Unkenntnis." unaware,
  demo "264-certificate" "Der Täter gebraucht eine erschlichene Bescheinigung im Subventionsverfahren." cert,
  demo "264-certificate-unused" "Die erschlichene Bescheinigung wird nicht gebraucht." { cert with certUsed := .no },
  demo "264-severe-case" "Besonders schwerer Fall mit allen Regelbeispielen." severeSub,
  demo "264-severe-office-abuse" "Der Täter mißbraucht seine Stellung als Amtsträger." { sub with officeAbuse := .yes },
  demo "264-severe-gross-selfishness" "Aus grobem Eigennutz wird eine Subvention großen Ausmaßes erlangt." { sub with grossSelfish := .yes, largeScale := .yes },
  demo "264-severe-official-helper" "Der Täter nutzt die Mithilfe eines mißbrauchenden Amtsträgers aus." { sub with officialHelp := .yes },
  demo "264-no-serious-feature" "Kein Regelbeispiel und kein besonders schwerer Fall." { sub with severe := .no, grossSelfish := .no, forgedDocs := .no, officeAbuse := .no, officialHelp := .no },
  demo "264-gang" "Der Täter handelt gewerbsmäßig als Mitglied einer Bande." gangSub,
  demo "264-gang-not-commercial" "Der Täter handelt nicht gewerbsmäßig." { gangSub with gewerbs := .no },
  demo "264-reckless" "Der Täter handelt leichtfertig." recklessSub,
  demo "264-reckless-certificate" "Leichtfertiger Gebrauch einer Bescheinigung ist nicht erfasst." { cert with intent := .no, reckless := .yes },
  demo "264-prevented-grant" "Der Täter verhindert freiwillig die Gewährung der Subvention." reueSub,
  demo "264-grant-fails-without-help" "Die Subvention wird ohne Zutun des Täters nicht gewährt, er bemüht sich ernsthaft." reueSub2,
  demo "264-no-serious-effort" "Die Subvention wird nicht gewährt, der Täter bemüht sich nicht." { reueSub2 with endeavoured := .no },
  demo "264-sentence-one-year" "Eine Freiheitsstrafe von eineinhalb Jahren wegen Subventionsbetrugs." sentenced,
  demo "264-sentence-short" "Nur elf Monate Freiheitsstrafe." { sentenced with sentenceMonths := some 11 },
  demo "264-sentence-open" "Die Höhe der Strafe ist offen." { sentenced with sentenceMonths := none },
  demo "264a-prospectus" "Ein Prospekt zum Vertrieb von Wertpapieren enthält unrichtige vorteilhafte Angaben." inv,
  demo "264a-raising-contribution" "Das Angebot betrifft die Erhöhung der Einlage." { inv with sale := .no, raise := .yes },
  demo "264a-concealment" "Der Täter verschweigt nachteilige Tatsachen." { inv with falseInfo := .no, concealed := .yes },
  demo "264a-small-circle" "Die Angaben richten sich nicht an einen größeren Kreis." { inv with largerCircle := .no },
  demo "264a-no-prospectus" "Die Angaben stehen nicht in einem Prospekt oder einer Übersicht." { inv with inProspect := .no },
  demo "264a-no-distribution" "Weder Vertrieb noch Angebot einer Einlagenerhöhung." { inv with sale := .no },
  demo "264a-managed-assets" "Die Tat bezieht sich auf Anteile an einem für fremde Rechnung verwalteten Vermögen." { inv with trustAssets := .yes },
  demo "264a-prevented-performance" "Der Täter verhindert freiwillig die Leistung des Erwerbers." { inv with preventedPerf := .yes },
  demo "264a-performance-fails" "Die Leistung unterbleibt ohne Zutun des Täters, er bemüht sich ernsthaft." { inv with notPerformedAnyway := .yes, endeavouredPerf := .yes },
  demo "265c-athlete-takes" "Ein Sportler lässt sich einen Vorteil für die Beeinflussung eines Spiels zugunsten des Gegners versprechen." sport,
  demo "265c-no-betting-gain" "Es wird kein Vermögensvorteil durch eine Sportwette erlangt." { sport with bettingGain := .no },
  demo "265c-not-organised-sport" "Die Veranstaltung ist nicht von einer Sportorganisation anerkannt." { sport with orgRecognised := .no },
  demo "265c-no-influence" "Der Täter beeinflusst den Wettbewerb nicht zugunsten des Gegners." { sport with favours := .no },
  demo "265c-open-advantage" "Ob ein Vorteil gefordert oder angenommen wurde, ist offen." { sport with takes := .unknown },
  demo "265c-not-a-player" "Der Täter ist weder Sportler noch Trainer." { sport with athlete := .no },
  demo "265c-offer-to-athlete" "Jemand gewährt einem Sportler einen Vorteil für die Manipulation." giverSport,
  demo "265c-coach" "Ein Trainer nimmt einen Vorteil an." coachSport,
  demo "265c-person-equated-with-coach" "Eine Person mit wesentlichem Einfluss auf die Aufstellung nimmt einen Vorteil an." coachEq,
  demo "265c-referee" "Ein Schiedsrichter nimmt einen Vorteil an und beeinflusst die Partie regelwidrig." refSport,
  demo "265c-referee-rule-abiding" "Der Schiedsrichter beeinflusst die Partie nicht regelwidrig." { refSport with breaksRules := .no },
  demo "265c-offer-to-referee" "Jemand gewährt einem Schiedsrichter einen Vorteil." refGive,
  demo "265d-professional-income-missing" "Die Teilnehmer erzielen keine erheblichen Einnahmen aus dem Sport." { sport with proIncome := .no },
  demo "265d-no-betting-needed" "Ohne Sportwette bleibt § 265d anwendbar." { sport with bettingGain := .no },
  demo "265e-severe-sports-case" "Besonders schwerer Fall mit Vorteil großen Ausmaßes und Gewerbsmäßigkeit." severeSport,
  demo "265e-gang" "Der Täter handelt als Bandenmitglied." { sport with severe := .yes, bande := .yes },
  demo "265e-not-severe" "Kein besonders schwerer Fall." { sport with severe := .no },
  demo "265e-no-basic-offence" "Es fehlt die Grundtat." { severeSport with takes := .no },
  demo "266b-card-misuse" "Der Karteninhaber mißbraucht die Möglichkeit, den Aussteller zur Zahlung zu veranlassen, und schädigt ihn." cardAct,
  demo "266b-no-damage" "Der Aussteller wird nicht geschädigt." { cardAct with damages := .no },
  demo "266b-no-misuse" "Die Karte wird nicht mißbraucht." { cardAct with misuse := .no },
  demo "266b-no-card" "Es wurde keine Scheck- oder Kreditkarte überlassen." { cardAct with card := .no },
  demo "266b-small-damage-with-complaint" "Geringer Schaden, Strafantrag liegt vor." lowCard,
  demo "266b-small-damage-public-interest" "Geringer Schaden, besonderes öffentliches Interesse." { lowCard with applied := .no, publicInterest := .yes },
  demo "266b-small-damage-no-complaint" "Geringer Schaden ohne Antrag und ohne öffentliches Interesse." { lowCard with applied := .no }
]

end Examples

def package : Package := ⟨"fraud-two",
  "Subventionsbetrug, Kapitalanlagebetrug, Sportwettbetrug, Manipulation berufssportlicher Wettbewerbe und Mißbrauch von Scheck- und Kreditkarten nach §§ 264 bis 266b StGB",
  Examples.cases⟩

end GermanLegalLean.StGB.FraudTwo
