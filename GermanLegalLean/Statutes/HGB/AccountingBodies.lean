import GermanLegalLean.Statutes.BGB.AvoidanceGrounds
import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.HGB.AccountingBodies

open BGB (Branch Package PackageCase)
open BGB.AvoidanceGrounds (Moment)

abbrev recognizeSource := "hgb.342q.1.1.ministry-recognises-private-body-by-contract"
abbrev groupSource := "hgb.342q.1.1.1.task-recommendations-on-group-accounting-principles"
abbrev adviceSource := "hgb.342q.1.1.2.task-advising-ministry-on-legislation"
abbrev representationSource := "hgb.342q.1.1.3.task-representing-germany-in-international-standard-setters"
abbrev interpretationSource := "hgb.342q.1.1.4.task-interpretations-of-international-standards"
abbrev independenceSource := "hgb.342q.1.2.only-body-with-independent-open-statute-may-be-recognised"
abbrev memberSource := "hgb.342q.1.3.membership-rights-only-exercised-by-preparers"
abbrev presumptionSource := "hgb.342q.2.1.announced-recommendations-presume-gob-compliance"
abbrev formSource := "hgb.342r.1.1.advisory-board-formed-at-ministry-of-justice"
abbrev ministriesSource := "hgb.342r.2.1.1.chair-from-ministry-of-justice-and-one-each-finance-and-economy"
abbrev companiesSource := "hgb.342r.2.2.four-representatives-of-companies"
abbrev auditorsSource := "hgb.342r.2.3.four-representatives-of-auditing-professions"
abbrev universitiesSource := "hgb.342r.2.4.two-representatives-of-universities"
abbrev appointSource := "hgb.342r.3.1.members-appointed-by-ministry-of-justice"
abbrev preparersSource := "hgb.342r.3.2.only-preparers-of-accounts-should-be-appointed"
abbrev independentSource := "hgb.342r.4.1.members-independent-and-not-bound-by-instructions"
abbrev honorarySource := "hgb.342r.4.2.board-work-is-honorary"
abbrev rulesSource := "hgb.342r.5.1.ministry-may-issue-rules-of-procedure"
abbrev committeesSource := "hgb.342r.6.1.board-may-set-up-committees-and-working-groups"
abbrev quorumSource := "hgb.342r.7.1.quorum-two-thirds-of-members-present"
abbrev majoritySource := "hgb.342r.7.2.majority-decides-chair-breaks-tie"
abbrev boardPresumptionSource := "hgb.342r.8.1.board-recommendations-presume-gob-compliance"
abbrev suppressedSource := "hgb.342r.9.1.no-board-where-body-is-recognised"

private def branch (subject : String) (t : Option Tick) (id : String) (sources : List String) (outcome : String)
    (g : Guard) : Branch String :=
  ⟨id, sources, subject, outcome, g, if g.established then t else none⟩

inductive Actor where
  | ministryOfJustice | board | other
  deriving BEq, DecidableEq, Repr

/-! ### § 342q Absatz 1: Anerkennung einer privatrechtlichen Einrichtung -/

inductive Duty where
  | groupRecommendations | legislativeAdvice | internationalRepresentation | ifrsInterpretations | other
  deriving BEq, DecidableEq, Repr

/-- Nur die vier in Absatz 1 Satz 1 genannten Aufgaben können übertragen werden. -/
def Duty.listed : Duty → Bool
  | .other => false
  | _ => true

structure Recognition where
  body : String
  atTime : Moment
  duties : List Duty
  recognizedBy : Actor
  privateLaw : Evidence := .unknown
  contract : Evidence := .unknown
  /-- Die Satzung gewährleistet unabhängige Entwicklung und Beschlussfassung ausschließlich durch Rechnungsleger. -/
  statuteIndependent : Evidence := .unknown
  /-- Das Verfahren bezieht die fachlich interessierte Öffentlichkeit ein. -/
  publicInvolved : Evidence := .unknown
  /-- Unternehmen oder Organisationen von Rechnungslegern sind Mitglied. -/
  organisationMembers : Evidence := .unknown
  memberRightsByPreparers : Evidence := .unknown
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Recognition.scope (a : Recognition) (source : String) : Guard := .all [
  .check "Die Einrichtung ist bezeichnet" (!a.body.isEmpty),
  .fact "Der ausgewiesene HGB-Stand gilt für den geprüften Zeitpunkt" a.pinnedVersionApplies [source]]

def Recognition.recognizes (a : Recognition) : Guard := .all [
  a.scope recognizeSource,
  .check "Das Bundesministerium der Justiz erkennt die Einrichtung an" (a.recognizedBy == .ministryOfJustice),
  .fact "Die Einrichtung ist privatrechtlich organisiert" a.privateLaw [recognizeSource],
  .fact "Die Anerkennung erfolgt durch Vertrag" a.contract [recognizeSource]]

def Recognition.assignable (a : Recognition) (d : Duty) : Guard := .all [
  a.recognizes,
  .check "Die Aufgabe gehört zu den in Absatz 1 Satz 1 genannten" d.listed,
  .check "Die Aufgabe ist der Einrichtung übertragen" (a.duties.contains d)]

def Recognition.statute (a : Recognition) : Guard := .all [
  a.scope independenceSource,
  .fact "Die Satzung gewährleistet unabhängige Entwicklung und Beschlussfassung ausschließlich durch Rechnungsleger"
    a.statuteIndependent [independenceSource],
  .fact "Das Verfahren bezieht die fachlich interessierte Öffentlichkeit ein" a.publicInvolved [independenceSource]]

def Recognition.eligible (a : Recognition) : Guard := .all [a.recognizes, a.statute]

def Recognition.memberRights (a : Recognition) : Guard := .all [
  a.scope memberSource,
  .any [
    .deny (.fact "Unternehmen oder Organisationen von Rechnungslegern sind Mitglied" a.organisationMembers [memberSource]),
    .fact "Die Mitgliedschaftsrechte werden nur von Rechnungslegern ausgeübt" a.memberRightsByPreparers [memberSource]]]

def Recognition.valid (a : Recognition) : Guard := .all [a.eligible, a.memberRights]

def Recognition.findings (a : Recognition) : List (Branch String) :=
  let b := branch a.body a.atTime.tick?
  [b "recognizes" [recognizeSource]
     "Das Bundesministerium der Justiz kann die Einrichtung durch Vertrag anerkennen" a.recognizes,
   b "group" [groupSource]
     "Die Entwicklung von Empfehlungen zur Konzernrechnungslegung kann übertragen werden" (a.assignable .groupRecommendations),
   b "advice" [adviceSource]
     "Die Beratung des Bundesministeriums der Justiz bei Gesetzgebungsvorhaben kann übertragen werden" (a.assignable .legislativeAdvice),
   b "representation" [representationSource]
     "Die Vertretung in internationalen Standardisierungsgremien kann übertragen werden" (a.assignable .internationalRepresentation),
   b "interpretation" [interpretationSource]
     "Die Erarbeitung von Interpretationen internationaler Standards kann übertragen werden" (a.assignable .ifrsInterpretations),
   b "statute" [independenceSource]
     "Die Satzung genügt den Anforderungen an Unabhängigkeit und Öffentlichkeit, sodass anerkannt werden darf" a.eligible,
   b "member-rights" [memberSource]
     "Mitgliedschaftsrechte werden nur von Rechnungslegern ausgeübt" a.memberRights,
   b "valid" [recognizeSource, independenceSource, memberSource]
     "Die Anerkennung ist zulässig" a.valid]

/-! ### § 342q Absatz 2 und § 342r Absatz 8: Vermutung der Beachtung der GoB -/

inductive Issuer where
  | recognizedBody | board | other
  deriving BEq, DecidableEq, Repr

structure Recommendation where
  title : String
  atTime : Moment
  issuer : Issuer
  /-- Anerkennung nach § 342q Absatz 1 Satz 1 beziehungsweise Bestehen des Beirats. -/
  issuerStatus : Evidence := .unknown
  announcedByMinistry : Evidence := .unknown
  observed : Evidence := .unknown
  concernsGroupGob : Evidence := .unknown
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Recommendation.presumes (a : Recommendation) (who : Issuer) (source : String) : Guard := .all [
  .check "Die Empfehlung ist bezeichnet" (!a.title.isEmpty),
  .fact "Der ausgewiesene HGB-Stand gilt für den geprüften Zeitpunkt" a.pinnedVersionApplies [source],
  .check "Die Empfehlung stammt vom maßgeblichen Urheber" (a.issuer == who),
  .fact "Der Urheber ist anerkannt beziehungsweise der Beirat besteht" a.issuerStatus [source],
  .fact "Das Bundesministerium der Justiz hat die Empfehlung bekanntgemacht" a.announcedByMinistry [source],
  .fact "Die Empfehlung ist beachtet worden" a.observed [source],
  .fact "Es geht um die Konzernrechnungslegung betreffende Grundsätze ordnungsmäßiger Buchführung" a.concernsGroupGob [source]]

def Recommendation.presumedByBody (a : Recommendation) : Guard := a.presumes .recognizedBody presumptionSource

def Recommendation.presumedByBoard (a : Recommendation) : Guard := a.presumes .board boardPresumptionSource

def Recommendation.findings (a : Recommendation) : List (Branch String) :=
  let b := branch a.title a.atTime.tick?
  [b "body" [presumptionSource]
     "Die Beachtung der Grundsätze ordnungsmäßiger Buchführung zur Konzernrechnungslegung wird vermutet" a.presumedByBody,
   b "board" [boardPresumptionSource]
     "Die Beachtung der Grundsätze ordnungsmäßiger Buchführung zur Konzernrechnungslegung wird aufgrund der Beiratsempfehlung vermutet"
     a.presumedByBoard]

/-! ### § 342r: Rechnungslegungsbeirat -/

structure Board where
  name : String
  atTime : Moment
  /-- Das Bundesministerium der Justiz erkennt eine Einrichtung nach § 342q Absatz 1 an. -/
  bodyRecognized : Evidence := .unknown
  ministryJustice : Nat := 0
  ministryFinance : Nat := 0
  ministryEconomy : Nat := 0
  companies : Nat := 0
  auditors : Nat := 0
  universities : Nat := 0
  chairFromJustice : Evidence := .unknown
  appointedByMinistry : Evidence := .unknown
  allPreparers : Evidence := .unknown
  independent : Evidence := .unknown
  honorary : Evidence := .unknown
  rulesBy : Actor := .other
  committeesBy : Actor := .other
  present : Nat := 0
  total : Nat := 0
  votesFor : Nat := 0
  votesAgainst : Nat := 0
  chairVotesFor : Evidence := .unknown
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Board.scope (a : Board) (source : String) : Guard := .all [
  .check "Der Beirat ist bezeichnet" (!a.name.isEmpty),
  .fact "Der ausgewiesene HGB-Stand gilt für den geprüften Zeitpunkt" a.pinnedVersionApplies [source]]

/-- Absatz 1 mit Vorbehalt des Absatzes 9: Der Beirat ist zu bilden, solange keine Einrichtung anerkannt ist. -/
def Board.due (a : Board) : Guard := .all [
  a.scope formSource,
  .deny (.fact "Das Bundesministerium der Justiz erkennt eine Einrichtung nach § 342q Absatz 1 an" a.bodyRecognized [formSource])]

def Board.suppressed (a : Board) : Guard := .all [
  a.scope suppressedSource,
  .fact "Das Bundesministerium der Justiz erkennt eine Einrichtung nach § 342q Absatz 1 an" a.bodyRecognized [suppressedSource]]

def Board.ministries (a : Board) : Guard := .all [
  a.scope ministriesSource,
  .check "Je ein Vertreter der drei Ministerien" (a.ministryJustice == 1 && a.ministryFinance == 1 && a.ministryEconomy == 1),
  .fact "Der Vertreter des Bundesministeriums der Justiz ist Vorsitzender" a.chairFromJustice [ministriesSource]]

def Board.companySeats (a : Board) : Guard := .all [
  a.scope companiesSource, .check "Vier Vertreter von Unternehmen" (a.companies == 4)]

def Board.auditorSeats (a : Board) : Guard := .all [
  a.scope auditorsSource, .check "Vier Vertreter der wirtschaftsprüfenden Berufe" (a.auditors == 4)]

def Board.universitySeats (a : Board) : Guard := .all [
  a.scope universitiesSource, .check "Zwei Vertreter der Hochschulen" (a.universities == 2)]

def Board.composition (a : Board) : Guard :=
  .all [a.ministries, a.companySeats, a.auditorSeats, a.universitySeats]

def Board.appointed (a : Board) : Guard := .all [
  a.scope appointSource, .fact "Das Bundesministerium der Justiz hat die Mitglieder berufen" a.appointedByMinistry [appointSource]]

def Board.preparersOnly (a : Board) : Guard := .all [
  a.appointed, a.scope preparersSource,
  .fact "Berufen sind nur Rechnungsleger" a.allPreparers [preparersSource]]

def Board.independence (a : Board) : Guard := .all [
  a.scope independentSource, .fact "Die Mitglieder sind unabhängig und nicht weisungsgebunden" a.independent [independentSource]]

def Board.honoraryWork (a : Board) : Guard := .all [
  a.scope honorarySource, .fact "Die Tätigkeit im Beirat ist ehrenamtlich" a.honorary [honorarySource]]

def Board.rulesOfProcedure (a : Board) : Guard := .all [
  a.scope rulesSource, .check "Die Geschäftsordnung erlässt das Bundesministerium der Justiz" (a.rulesBy == .ministryOfJustice)]

def Board.committees (a : Board) : Guard := .all [
  a.due, a.scope committeesSource, .check "Fachausschüsse und Arbeitskreise setzt der Beirat ein" (a.committeesBy == .board)]

def Board.quorum (a : Board) : Guard := .all [
  a.scope quorumSource,
  .check "Mindestens zwei Drittel der Mitglieder sind anwesend" (a.total > 0 && 3 * a.present ≥ 2 * a.total && a.present ≤ a.total)]

def Board.carried (a : Board) : Guard := .all [
  a.quorum, a.scope majoritySource,
  .any [.check "Die Ja-Stimmen überwiegen" (a.votesFor > a.votesAgainst),
        .all [.check "Es besteht Stimmengleichheit" (a.votesFor == a.votesAgainst),
              .fact "Der Vorsitzende stimmt zu" a.chairVotesFor [majoritySource]]]]

def Board.findings (a : Board) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "due" [formSource] "Beim Bundesministerium der Justiz ist ein Rechnungslegungsbeirat zu bilden" a.due,
   b "ministries" [ministriesSource]
     "Der Beirat hat den Vorsitzenden aus dem Bundesministerium der Justiz und je einen Vertreter der Ministerien der Finanzen und für Wirtschaft" a.ministries,
   b "companies" [companiesSource] "Vier Vertreter von Unternehmen gehören dem Beirat an" a.companySeats,
   b "auditors" [auditorsSource] "Vier Vertreter der wirtschaftsprüfenden Berufe gehören dem Beirat an" a.auditorSeats,
   b "universities" [universitiesSource] "Zwei Vertreter der Hochschulen gehören dem Beirat an" a.universitySeats,
   b "appointed" [appointSource] "Die Mitglieder sind vom Bundesministerium der Justiz berufen" a.appointed,
   b "preparers" [preparersSource] "Die Berufung entspricht der Sollvorgabe, nur Rechnungsleger zu berufen" a.preparersOnly,
   b "independence" [independentSource] "Die Mitglieder sind unabhängig und nicht weisungsgebunden" a.independence,
   b "honorary" [honorarySource] "Die Beiratstätigkeit ist ehrenamtlich" a.honoraryWork,
   b "rules" [rulesSource] "Das Bundesministerium der Justiz kann die Geschäftsordnung erlassen" a.rulesOfProcedure,
   b "committees" [committeesSource] "Der Beirat kann Fachausschüsse und Arbeitskreise einsetzen" a.committees,
   b "quorum" [quorumSource] "Der Beirat ist beschlussfähig" a.quorum,
   b "carried" [majoritySource] "Der Beschluss kommt zustande" a.carried,
   b "suppressed" [suppressedSource] "Die Bildung des Beirats unterbleibt, weil eine Einrichtung anerkannt ist" a.suppressed]

namespace Examples

def evaluation : Moment := ⟨date("2026-12-10"), 0⟩

def recognition : Recognition :=
  { body := "Standardisierungsrat für Konzernrechnungslegung e. V.", atTime := evaluation,
    duties := [.groupRecommendations, .legislativeAdvice, .internationalRepresentation, .ifrsInterpretations],
    recognizedBy := .ministryOfJustice, privateLaw := .yes, contract := .yes, statuteIndependent := .yes,
    publicInvolved := .yes, organisationMembers := .no, pinnedVersionApplies := .yes }

theorem recognition_needs_ministry_contract_independent_statute_and_preparer_rights :
    recognition.valid.established ∧
    ({ recognition with recognizedBy := .other } : Recognition).recognizes.established false ∧
    ({ recognition with contract := .no } : Recognition).valid.established false ∧
    ({ recognition with statuteIndependent := .no } : Recognition).eligible.established false ∧
    ({ recognition with publicInvolved := .no } : Recognition).eligible.established false ∧
    !({ recognition with statuteIndependent := .unknown } : Recognition).eligible.established ∧
    ({ recognition with organisationMembers := .yes, memberRightsByPreparers := .yes } : Recognition).memberRights.established ∧
    ({ recognition with organisationMembers := .yes, memberRightsByPreparers := .no } : Recognition).valid.established false := by
  decide +kernel

theorem only_the_four_listed_duties_can_be_transferred :
    (recognition.assignable .groupRecommendations).established ∧
    (recognition.assignable .legislativeAdvice).established ∧
    (recognition.assignable .internationalRepresentation).established ∧
    (recognition.assignable .ifrsInterpretations).established ∧
    (({ recognition with duties := [.other] } : Recognition).assignable .other).established false ∧
    (({ recognition with duties := [.groupRecommendations] } : Recognition).assignable .legislativeAdvice).established false := by
  decide +kernel

def recommendation : Recommendation :=
  { title := "Empfehlung zur Konzern-Kapitalflussrechnung", atTime := evaluation, issuer := .recognizedBody,
    issuerStatus := .yes, announcedByMinistry := .yes, observed := .yes, concernsGroupGob := .yes,
    pinnedVersionApplies := .yes }

theorem gob_presumed_only_for_announced_and_observed_recommendations :
    recommendation.presumedByBody.established ∧
    ({ recommendation with issuer := .board } : Recommendation).presumedByBoard.established ∧
    ({ recommendation with announcedByMinistry := .no } : Recommendation).presumedByBody.established false ∧
    ({ recommendation with observed := .no } : Recommendation).presumedByBody.established false ∧
    ({ recommendation with issuerStatus := .no } : Recommendation).presumedByBody.established false ∧
    ({ recommendation with issuer := .other } : Recommendation).presumedByBody.established false ∧
    recommendation.presumedByBoard.established false ∧
    !({ recommendation with observed := .unknown } : Recommendation).presumedByBody.established := by
  decide +kernel

def board : Board :=
  { name := "Rechnungslegungsbeirat", atTime := evaluation, bodyRecognized := .no,
    ministryJustice := 1, ministryFinance := 1, ministryEconomy := 1, companies := 4, auditors := 4, universities := 2,
    chairFromJustice := .yes, appointedByMinistry := .yes, allPreparers := .yes, independent := .yes, honorary := .yes,
    rulesBy := .ministryOfJustice, committeesBy := .board, present := 10, total := 15, votesFor := 6, votesAgainst := 4,
    pinnedVersionApplies := .yes }

theorem board_has_fixed_composition_and_is_formed_only_without_recognised_body :
    board.due.established ∧ board.composition.established ∧ !board.suppressed.established ∧
    ({ board with bodyRecognized := .yes } : Board).suppressed.established ∧
    ({ board with bodyRecognized := .yes } : Board).due.established false ∧
    ({ board with companies := 3 } : Board).composition.established false ∧
    ({ board with universities := 3 } : Board).universitySeats.established false ∧
    ({ board with chairFromJustice := .no } : Board).ministries.established false ∧
    ({ board with ministryFinance := 0 } : Board).ministries.established false := by
  decide +kernel

theorem board_members_are_independent_honorary_and_appointed_by_the_ministry :
    board.appointed.established ∧ board.preparersOnly.established ∧ board.independence.established ∧
    board.honoraryWork.established ∧ board.rulesOfProcedure.established ∧ board.committees.established ∧
    ({ board with independent := .no } : Board).independence.established false ∧
    ({ board with allPreparers := .no } : Board).preparersOnly.established false ∧
    ({ board with rulesBy := .board } : Board).rulesOfProcedure.established false ∧
    ({ board with committeesBy := .ministryOfJustice } : Board).committees.established false ∧
    !({ board with honorary := .unknown } : Board).honoraryWork.established := by
  decide +kernel

theorem board_decides_with_two_thirds_quorum_and_the_chairs_casting_vote :
    board.quorum.established ∧ board.carried.established ∧
    ({ board with present := 10 } : Board).quorum.established ∧
    ({ board with present := 9 } : Board).quorum.established false ∧
    ({ board with present := 8 } : Board).quorum.established false ∧
    ({ board with present := 8 } : Board).carried.established false ∧
    ({ board with votesFor := 4, chairVotesFor := .yes } : Board).carried.established ∧
    ({ board with votesFor := 4, chairVotesFor := .no } : Board).carried.established false ∧
    !({ board with votesFor := 4 } : Board).carried.established := by
  decide +kernel

private def recognitionCase (id description : String) (a : Recognition) : PackageCase :=
  ⟨"hgb-accounting-bodies-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Geprüft sind die Voraussetzungen der Anerkennung einer Einrichtung nach § 342q Absatz 1. Satzung, Verfahren und Mitgliedschaftsrechte werden als Belege eingegeben."]⟩

private def recommendationCase (id description : String) (a : Recommendation) : PackageCase :=
  ⟨"hgb-accounting-bodies-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Geprüft ist allein die Vermutung der Beachtung der Grundsätze ordnungsmäßiger Buchführung nach § 342q Absatz 2 und § 342r Absatz 8; sie ist widerleglich."]⟩

private def boardCase (id description : String) (a : Board) : PackageCase :=
  ⟨"hgb-accounting-bodies-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Geprüft sind Bildung, Zusammensetzung, Stellung der Mitglieder und Beschlussfassung des Rechnungslegungsbeirats nach § 342r."]⟩

def cases : List PackageCase := [
  recognitionCase "recognized-body" "Das Ministerium erkennt einen privatrechtlichen Verein durch Vertrag an und überträgt ihm alle vier Aufgaben." recognition,
  recognitionCase "members-preparers-only" "Unternehmen sind Mitglied; ihre Mitgliedschaftsrechte üben nur Rechnungsleger aus."
    { recognition with organisationMembers := .yes, memberRightsByPreparers := .yes },
  recognitionCase "members-rights-by-others" "Unternehmen sind Mitglied; ihre Rechte üben auch Nichtrechnungsleger aus."
    { recognition with organisationMembers := .yes, memberRightsByPreparers := .no },
  recognitionCase "no-independence" "Die Satzung gewährleistet keine unabhängige Entwicklung durch Rechnungsleger."
    { recognition with statuteIndependent := .no },
  recognitionCase "public-not-involved" "Das Verfahren bezieht die Fachöffentlichkeit nicht ein."
    { recognition with publicInvolved := .no },
  recognitionCase "no-contract" "Die Anerkennung erfolgt ohne Vertrag."
    { recognition with contract := .no },
  recognitionCase "other-authority" "Eine andere Stelle als das Bundesministerium der Justiz erkennt an."
    { recognition with recognizedBy := .other },
  recognitionCase "unlisted-duty" "Übertragen werden soll eine Aufgabe außerhalb der vier Nummern."
    { recognition with duties := [.groupRecommendations, .other] },
  recognitionCase "statute-open" "Ob die Satzung die Unabhängigkeit gewährleistet, ist offen."
    { recognition with statuteIndependent := .unknown },
  recommendationCase "announced-recommendation" "Die Empfehlung einer anerkannten Einrichtung ist bekanntgemacht und beachtet worden." recommendation,
  recommendationCase "board-recommendation" "Die bekanntgemachte Empfehlung des Beirats ist beachtet worden."
    { recommendation with issuer := .board },
  recommendationCase "not-announced" "Das Ministerium hat die Empfehlung nicht bekanntgemacht."
    { recommendation with announcedByMinistry := .no },
  recommendationCase "not-observed" "Die Empfehlung ist nicht beachtet worden."
    { recommendation with observed := .no },
  recommendationCase "body-not-recognised" "Die Einrichtung ist nicht nach § 342q Absatz 1 Satz 1 anerkannt."
    { recommendation with issuerStatus := .no },
  recommendationCase "private-recommendation" "Die Empfehlung stammt von einem privaten Verband ohne Anerkennung."
    { recommendation with issuer := .other },
  recommendationCase "observance-open" "Ob die Empfehlung beachtet wurde, ist offen."
    { recommendation with observed := .unknown },
  boardCase "board-formed" "Es ist keine Einrichtung anerkannt; der Beirat ist ordnungsgemäß besetzt und beschließt mit Mehrheit." board,
  boardCase "body-recognised" "Das Ministerium erkennt eine Einrichtung an; die Bildung des Beirats unterbleibt."
    { board with bodyRecognized := .yes },
  boardCase "too-few-company-seats" "Nur drei Vertreter von Unternehmen sind berufen."
    { board with companies := 3 },
  boardCase "chair-not-from-justice" "Den Vorsitz führt nicht der Vertreter des Bundesministeriums der Justiz."
    { board with chairFromJustice := .no },
  boardCase "not-independent" "Die Mitglieder sind an Weisungen gebunden."
    { board with independent := .no },
  boardCase "no-preparers-only" "Berufen wurden auch Personen, die keine Rechnungsleger sind."
    { board with allPreparers := .no },
  boardCase "rules-by-board" "Die Geschäftsordnung gibt sich der Beirat selbst."
    { board with rulesBy := .board },
  boardCase "quorum-missing" "Nur acht von fünfzehn Mitgliedern sind anwesend."
    { board with present := 8 },
  boardCase "tie-chair-for" "Stimmengleichheit; der Vorsitzende stimmt zu."
    { board with votesFor := 4, chairVotesFor := .yes },
  boardCase "tie-chair-against" "Stimmengleichheit; der Vorsitzende stimmt dagegen."
    { board with votesFor := 4, chairVotesFor := .no },
  boardCase "tie-chair-open" "Stimmengleichheit; die Stimme des Vorsitzenden ist offen."
    { board with votesFor := 4 }
]

end Examples

def package : Package := ⟨"accounting-bodies", "Rechnungslegungsgremium und Rechnungslegungsbeirat nach §§ 342q–342r HGB", Examples.cases⟩

end GermanLegalLean.HGB.AccountingBodies
