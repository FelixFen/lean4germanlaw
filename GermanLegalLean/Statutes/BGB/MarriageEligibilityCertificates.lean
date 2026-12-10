import GermanLegalLean.Statutes.BGB.MarriageImpediments
import GermanLegalLean.Statutes.BGB.Deadlines

namespace GermanLegalLean.BGB.MarriageEligibilityCertificates

open MarriageImpediments (Case)
open Deadlines (Date)

abbrev requirementSource := "bgb.1309.1.1.foreign-law-certificate-requirement"
abbrev equivalentSource := "bgb.1309.1.2.equivalent-public-or-treaty-document"
abbrev durationSource := "bgb.1309.1.3.certificate-six-month-and-shorter-duration"
abbrev presidentSource := "bgb.1309.2.1.designated-appellate-court-president-may-exempt"
abbrev regularSource := "bgb.1309.2.2.stateless-abroad-and-nationals-without-certificates"
abbrev exceptionalSource := "bgb.1309.2.3.exceptional-exemption-for-other-foreign-nationals"
abbrev waiverDurationSource := "bgb.1309.2.4.exemption-lasts-six-months"

private def fact (refs : List String) (label : String) (e : Evidence) : Guard := .fact label e refs

private def dayLE (first last : Date) : Bool := compare first last != .gt
private def dayLT (first last : Date) : Bool := compare first last == .lt

private def sixMonths (start : Date) : Option Date :=
  (Deadlines.evaluate .statute (.period start .event (.months 6) .other)).firstAfter?

private def withKnownDates (refs : List String) (description : String) (first second : Evidence)
    (comparison : Guard) : Guard :=
  match first, second with
  | .yes, .yes => .all [fact refs description .yes, comparison]
  | .disputed, _ | _, .disputed => fact refs description .disputed
  | _, _ => fact refs description .unknown

private def emit (id subject outcome : String) (refs : List String) (g : Guard) (time : Tick) : Branch String :=
  ⟨id, refs, subject, outcome, g, if g.established then some time else none⟩

structure Review where
  marriage : Case
  person : String
  weddingDate : Date
  weddingDateLegallyAttributed : Evidence := .unknown
  foreignLawGovernsMarriageRequirementsForThisPerson : Evidence := .unknown
  germanLawAppliesUnderEgbgbArticle13Section2ToThisRequirement : Evidence := .unknown
  exemptForRenewalUnderSection1305 : Evidence := .unknown
  deriving Repr

def Review.requirement (r : Review) : Guard :=
  let refs := [requirementSource]
  let k := r.marriage.key
  .all [.check "Die beabsichtigte Eheschließung und der genau geprüfte Beteiligte sind bezeichnet"
      (!k.marriage.isEmpty && !k.first.isEmpty && !k.second.isEmpty && k.first != k.second && k.contains r.person),
    fact refs "Prüfung gehört zur bezeichneten Eheschließung und zu dem dafür angesetzten Zeitpunkt"
      r.marriage.legalReviewConcernsThisMarriageAtThisTime,
    fact refs "Der gepinnte Wortlaut ist für diese Eheschließung maßgeblich" r.marriage.pinnedRulesApply,
    fact refs "Der Kalendertag ist der für die beabsichtigte Eheschließung geprüfte Tag" r.weddingDateLegallyAttributed,
    fact refs "Die Voraussetzungen der Eheschließung dieser Person unterliegen in der geprüften Hinsicht ausländischem Recht"
      r.foreignLawGovernsMarriageRequirementsForThisPerson,
    .deny (fact refs "Deutsches Recht ist insoweit nach Art. 13 Abs. 2 EGBGB maßgeblich"
      r.germanLawAppliesUnderEgbgbArticle13Section2ToThisRequirement),
    .deny (fact refs "Für diese erneute Eheschließung greift die besondere Befreiung nach § 1305 Abs. 2 Satz 2"
      r.exemptForRenewalUnderSection1305)]

inductive DocumentIssuer where
  | internalAuthority (competentAuthorityOfHomeCountry : Evidence)
  | europeanPublicDocument (meetsArticle3Number1LetterE : Evidence)
  | treatyAuthority (issuerUnderApplicableHomeCountryTreaty : Evidence)
  | other | unknown | disputed
  deriving Repr

def DocumentIssuer.qualifies (i : DocumentIssuer) : Guard :=
  match i with
  | .internalAuthority e => fact [requirementSource] "Zeugnis der zuständigen inneren Behörde des Heimatstaates" e
  | .europeanPublicDocument e => fact [equivalentSource] "Urkunde nach Art. 3 Nr. 1 Buchstabe e der Verordnung (EU) 2016/1191" e
  | .treatyAuthority e => fact [equivalentSource] "Bescheinigung der nach dem anwendbaren Staatsvertrag dafür vorgesehenen Stelle" e
  | .other => .bottom
  | .unknown => fact [requirementSource, equivalentSource] "Ausstellende Behörde oder gleichgestellte Stelle ist geprüft" .unknown
  | .disputed => fact [requirementSource, equivalentSource] "Rechtliche Zuordnung des Ausstellers ist streitig" .disputed

inductive ShorterDuration where
  | noShorterDuration (documentInspected : Evidence)
  | writtenBoundary (firstExcluded : Date) (legallyEffectiveForThisDocument : Evidence)
  | unknown | disputed
  deriving Repr

def ShorterDuration.liveAt (s : ShorterDuration) (issued date : Date) : Guard :=
  let refs := [durationSource]
  match s with
  | .noShorterDuration .yes => .top
  | .writtenBoundary firstExcluded .yes =>
    if dayLT issued firstExcluded then
      .check "Die im Zeugnis bestimmte Geltung umfasst den Eheschließungstag" (dayLT date firstExcluded)
    else fact refs "Die ausgewiesene Geltungsdauer lässt sich dem ausgestellten Zeugnis kalendermäßig zuordnen" .unknown
  | .noShorterDuration .disputed | .writtenBoundary _ .disputed | .disputed =>
    fact refs "Eine kürzere Geltungsdauer ist streitig" .disputed
  | _ => fact refs "Eine kürzere, im Zeugnis ausdrücklich angegebene Geltungsdauer ist geprüft" .unknown

structure Certificate where
  marriage : MarriageImpediments.Key
  who : String
  id : String
  homeCountry : String
  homeCountryLawCorrectlyApplied : Evidence := .unknown
  issuer : DocumentIssuer := .unknown
  attestsNoImpedimentForThisMarriage : Evidence := .unknown
  issueDate : Date
  issueDateEstablished : Evidence := .unknown
  presentByWedding : Evidence := .unknown
  shorterDuration : ShorterDuration := .unknown
  deriving Repr

def Certificate.scope (c : Certificate) (r : Review) : Guard :=
  let refs := [requirementSource, equivalentSource]
  .all [r.requirement,
    .check "Zeugnis, geprüfte Person und konkrete Eheschließung sind bezeichnet"
      (c.marriage == r.marriage.key && c.who == r.person && !c.id.isEmpty && !c.homeCountry.isEmpty),
    fact refs "Heimatstaat und seine für das konkrete Zeugnis maßgebliche Rechtsordnung sind festgestellt"
      c.homeCountryLawCorrectlyApplied,
    c.issuer.qualifies,
    fact refs "Das Dokument bezeugt das Fehlen eines Ehehindernisses für diese Eheschließung nach Heimatrecht"
      c.attestsNoImpedimentForThisMarriage]

def Certificate.stillInForce (c : Certificate) (r : Review) : Guard :=
  let refs := [durationSource]
  withKnownDates refs "Ausstellungs- und Eheschließungstag sind der konkreten Prüfung rechtlich zugeordnet"
    c.issueDateEstablished r.weddingDateLegallyAttributed (.all [
    .check "Die Eheschließung liegt nicht vor dem Ausstellungstag" (dayLE c.issueDate r.weddingDate),
    match sixMonths c.issueDate with
    | some boundary => .check "Die gesetzliche Sechsmonatsgrenze ist nicht überschritten" (dayLT r.weddingDate boundary)
    | none => fact refs "Kalendermäßige Sechsmonatsgrenze seit Ausstellung ist festgestellt" .unknown,
    c.shorterDuration.liveAt c.issueDate r.weddingDate])

def Certificate.present (c : Certificate) (r : Review) : Guard := .all [
  c.scope r, c.stillInForce r,
  fact [requirementSource] "Das konkrete Zeugnis ist spätestens für diese Eheschließung beigebracht"
    c.presentByWedding]

inductive ResidenceStatus where
  | stateless (habituallyResidentAbroad : Evidence)
  | citizen (homeCountry : String) (authoritiesIssueEligibleCertificates : Evidence)
      (specialCase : Evidence)
  | unknown | disputed
  deriving Repr

def ResidenceStatus.regular (s : ResidenceStatus) : Guard :=
  let refs := [regularSource]
  match s with
  | .stateless abroad => fact refs "Gewöhnlicher Aufenthalt der staatenlosen Person im Ausland" abroad
  | .citizen state issues _ => .all [.check "Der Heimatstaat ist bezeichnet" !state.isEmpty,
      .deny (fact refs "Die Behörden des Heimatstaates stellen Zeugnisse im Sinne von Absatz 1 aus" issues)]
  | .unknown => fact refs "Staatsangehörigkeit oder Staatenlosigkeit und Wohn- oder Behördenlage sind geprüft" .unknown
  | .disputed => fact refs "Staatsangehörigkeit oder maßgebliche persönliche Voraussetzungen sind streitig" .disputed

def ResidenceStatus.exceptional (s : ResidenceStatus) : Guard :=
  let refs := [exceptionalSource]
  match s with
  | .citizen state issues special => .all [.check "Der betreffende Heimatstaat ist bezeichnet" !state.isEmpty,
      fact refs "Die Heimatbehörden stellen grundsätzlich Ehefähigkeitszeugnisse aus" issues,
      fact refs "Für diese Person und Eheschließung ist der rechtliche besondere Fall festgestellt" special]
  | .stateless _ => .bottom
  | .unknown => fact refs "Staatsangehörigkeit und besonderer Fall sind geprüft" .unknown
  | .disputed => fact refs "Persönlicher Anwendungsbereich der Ausnahme ist streitig" .disputed

structure WaiverFile where
  marriage : MarriageImpediments.Key
  who : String
  registrar : String
  registryDistrict : String
  appellateDistrict : String
  president : String
  registeredWeddingAtThisRegistrar : Evidence := .unknown
  competentAppellateCourtPresidentForThisRegistration : Evidence := .unknown
  applicantStatus : ResidenceStatus := .unknown
  deriving Repr

def WaiverFile.scope (w : WaiverFile) (r : Review) : Guard :=
  let refs := [presidentSource]
  .all [r.requirement,
    .check "Eheschließung, betroffene Person, Anmeldestandesamt, Bezirk und Präsident sind genau bezeichnet"
      (w.marriage == r.marriage.key && w.who == r.person && !w.registrar.isEmpty && !w.president.isEmpty &&
        !w.appellateDistrict.isEmpty && w.registryDistrict == w.appellateDistrict),
    fact refs "Die Eheschließung ist beim bezeichneten Standesamt angemeldet" w.registeredWeddingAtThisRegistrar,
    fact refs "Es handelt sich um den Präsidenten des Oberlandesgerichts für den Bezirk des Sitzes dieses Standesamts"
      w.competentAppellateCourtPresidentForThisRegistration]

def WaiverFile.mayGrant (w : WaiverFile) (r : Review) : Guard :=
  .all [w.scope r, .any [w.applicantStatus.regular, w.applicantStatus.exceptional]]

structure WaiverDecision where
  application : WaiverFile
  id : String
  effectiveFrom : Date
  effectiveForThisWedding : Evidence := .unknown
  effectiveDateOfThisDecision : Evidence := .unknown
  deriving Repr

def WaiverDecision.inForce (w : WaiverDecision) (r : Review) : Guard :=
  let refs := [presidentSource, waiverDurationSource]
  .all [w.application.mayGrant r,
    .check "Die Befreiungsentscheidung ist bezeichnet" !w.id.isEmpty,
    fact refs "Der zuständige Präsident hat genau diese Befreiung wirksam erteilt" w.effectiveForThisWedding,
    withKnownDates refs "Eheschließungstag und Beginn der Geltungsdauer der Befreiung sind festgestellt"
      w.effectiveDateOfThisDecision r.weddingDateLegallyAttributed (.all [
        .check "Die Eheschließung liegt seit dem Geltungsbeginn" (dayLE w.effectiveFrom r.weddingDate),
        match sixMonths w.effectiveFrom with
        | some boundary => .check "Die Eheschließung liegt innerhalb der Sechsmonatsdauer der Befreiung"
            (dayLT r.weddingDate boundary)
        | none => fact refs "Sechsmonatsgrenze der Befreiung ist bestimmt" .unknown])]

def certificateRules (r : Review) (c : Certificate) : List (Branch String) :=
  let time := r.marriage.atTime
  [
    emit "1309-foreign-law-certificate-is-ordinarily-required" r.person
      "Für diese Eheschließung gilt das grundsätzliche Erfordernis eines Ehefähigkeitszeugnisses."
      [requirementSource] r.requirement time,
    emit "1309-document-qualifies-as-marriage-eligibility-certificate" c.id
      "Das Dokument gehört für diese Eheschließung zu den gesetzlichen Ehefähigkeitszeugnissen."
      [requirementSource, equivalentSource] (c.scope r) time,
    emit "1309-certificate-was-provided-in-force" c.id
      "Ein einschlägiges, am Eheschließungstag gültiges Ehefähigkeitszeugnis ist beigebracht."
      [requirementSource, equivalentSource, durationSource] (c.present r) time,
    emit "1309-certificate-has-lost-force-by-wedding" c.id
      "Ein früher ausgestelltes Ehefähigkeitszeugnis hat am Eheschließungstag durch Zeitablauf seine Geltung verloren."
      [durationSource]
      (.all [c.scope r, withKnownDates [durationSource] "Die für den Zeitablauf verglichenen Tage stehen fest"
        c.issueDateEstablished r.weddingDateLegallyAttributed
        (.all [.check "Das Zeugnis wurde spätestens am Eheschließungstag ausgestellt" (dayLE c.issueDate r.weddingDate),
          .deny (c.stillInForce r)])]) time]

def waiverRules (r : Review) (w : WaiverDecision) : List (Branch String) :=
  let a := w.application
  let time := r.marriage.atTime
  [
    emit "1309-presidential-waiver-ordinary-grounds" r.person
      "Die gesetzliche Regelgruppe für eine Befreiung durch den zuständigen Präsidenten des Oberlandesgerichts ist erfüllt."
      [presidentSource, regularSource] (.all [a.scope r, a.applicantStatus.regular]) time,
    emit "1309-presidential-waiver-exceptional-grounds" r.person
      "Der zuständige Präsident darf wegen des festgestellten besonderen Falls eine Befreiung erteilen."
      [presidentSource, exceptionalSource] (.all [a.scope r, a.applicantStatus.exceptional]) time,
    emit "1309-presidential-waiver-is-in-force" r.person
      "Für diese Eheschließung gilt die wirksam erteilte Befreiung innerhalb ihrer Sechsmonatsdauer."
      [presidentSource, waiverDurationSource] (w.inForce r) time]

namespace Examples

open Std.Time

private def date := PlainDate.ofYearMonthDayClip
private def issue := date 2024 8 31
private def lastDay := date 2025 2 28
private def firstExcluded := date 2025 3 1

private def r : Review :=
  ⟨⟨⟨"Eheschließung E44", "Sami", "Noa"⟩, 40, 60, .yes, .yes⟩,
    "Sami", lastDay, .yes, .yes, .no, .no⟩

private def doc (issuer : DocumentIssuer := .internalAuthority .yes) : Certificate :=
  ⟨r.marriage.key, r.person, "Zeugnis CF9", "Heimatstaat H", .yes, issuer, .yes, issue,
    .yes, .yes, .noShorterDuration .yes⟩

private def waiver (s : ResidenceStatus := .citizen "Heimatstaat H" .no .no) : WaiverDecision :=
  ⟨⟨r.marriage.key, r.person, "Standesamt S", "Bezirk D", "Bezirk D", "Präsident P", .yes, .yes, s⟩,
    "Befreiung BF3", issue, .yes, .yes⟩

private def undecided (g : Guard) : Bool := !g.established && !g.established false

set_option maxHeartbeats 9500000
set_option maxRecDepth 18000

theorem the_certificate_requirement_respects_the_governing_law_and_the_renewal_exemption :
    r.requirement.established = true ∧
    ({r with marriage.asOf := 35}.requirement).established = true ∧
    ({r with foreignLawGovernsMarriageRequirementsForThisPerson := .no}.requirement).established false = true ∧
    ({r with germanLawAppliesUnderEgbgbArticle13Section2ToThisRequirement := .yes}.requirement).established false = true ∧
    ({r with exemptForRenewalUnderSection1305 := .yes}.requirement).established false = true ∧
    undecided {r with exemptForRenewalUnderSection1305 := .unknown}.requirement := by decide

theorem a_provided_document_must_be_the_right_home_country_certificate_or_an_equivalent :
    ((doc (.internalAuthority .yes)).present r).established = true ∧
    ((doc (.europeanPublicDocument .yes)).present r).established = true ∧
    ((doc (.treatyAuthority .yes)).present r).established = true ∧
    ((doc .other).present r).established false = true ∧
    ({doc (.internalAuthority .yes) with attestsNoImpedimentForThisMarriage := .no}.present r).established false = true ∧
    ({doc (.internalAuthority .yes) with presentByWedding := .no}.present r).established false = true := by decide

theorem six_calendar_months_are_rounded_at_month_end_and_a_shorter_duration_controls :
    let correct := doc (.internalAuthority .yes)
    sixMonths issue = some firstExcluded ∧
    (correct.present r).established = true ∧
    (correct.present {r with weddingDate := firstExcluded}).established false = true ∧
    ({correct with shorterDuration := .writtenBoundary (date 2025 2 15) .yes}.present r).established false = true ∧
    undecided ({correct with issueDateEstablished := .unknown}.present {r with weddingDate := firstExcluded}) := by
  decide

theorem the_appellate_president_uses_regular_or_exceptional_grounds_within_six_months :
    ((waiver (.stateless .yes)).inForce r).established = true ∧
    ((waiver (.stateless .no)).inForce r).established false = true ∧
    ((waiver (.citizen "Heimatstaat H" .no .no)).inForce r).established = true ∧
    ((waiver (.citizen "Heimatstaat H" .yes .no)).inForce r).established false = true ∧
    ((waiver (.citizen "Heimatstaat H" .yes .yes)).inForce r).established = true ∧
    ({waiver (.citizen "Heimatstaat H" .no .no) with application.appellateDistrict := "unzuständig"}.inForce r).established false = true ∧
    ((waiver (.citizen "Heimatstaat H" .no .no)).inForce {r with weddingDate := firstExcluded}).established false = true := by decide

private def demo (id description : String) (rows : List (Branch String)) : PackageCase :=
  ⟨"MEC-" ++ id, description, rows, some r.marriage.asOf, [], []⟩

def cases : List PackageCase := [
  demo "ORDINARY-FOREIGN-AUTHORITY" "Das Zeugnis der zuständigen Behörde des Heimatstaates ist rechtzeitig beigebracht."
    (certificateRules r (doc (.internalAuthority .yes))),
  demo "EUROPEAN-EQUIVALENT" "Die beigebrachte Urkunde der zuständigen Stelle erfüllt die Merkmale der in Satz 2 bezeichneten EU-Verordnung."
    (certificateRules r (doc (.europeanPublicDocument .yes))),
  demo "TREATY-EQUIVALENT" "Eine nach dem maßgeblichen Staatsvertrag zuständige Stelle hat die Bescheinigung ausgestellt."
    (certificateRules r (doc (.treatyAuthority .yes))),
  demo "UNCOVERED-FOREIGN-DOCUMENT" "Das vorgelegte Schriftstück stammt nach der Prüfung aus keiner der vorgesehenen Quellen."
    (certificateRules r (doc .other)),
  demo "GERMAN-LAW-OVERRIDES" "Für dieses Ehehindernis ist anstelle des einschlägigen ausländischen Rechts deutsches Recht nach Art. 13 Absatz 2 EGBGB maßgeblich."
    (certificateRules {r with germanLawAppliesUnderEgbgbArticle13Section2ToThisRequirement := .yes}
      (doc (.internalAuthority .yes))),
  demo "RENEWAL-EXEMPTION" "Die besondere Befreiung für eine erneute Eheschließung nach § 1305 ist festgestellt."
    (certificateRules {r with exemptForRenewalUnderSection1305 := .yes} (doc (.internalAuthority .yes))),
  demo "SIX-MONTH-BOUNDARY" "Die geplante Eheschließung liegt erstmals außerhalb der ab Monatsende berechneten gesetzlichen Geltungszeit."
    (certificateRules {r with weddingDate := firstExcluded} (doc (.internalAuthority .yes))),
  demo "SHORTER-TERM" "Das frühere Ende der ausdrücklich kürzer angegebenen Geltungszeit ist erreicht."
    (certificateRules r {doc (.internalAuthority .yes) with shorterDuration := .writtenBoundary (date 2025 2 15) .yes}),
  demo "STATELESS-ABROAD" "Die staatenlose Person hat ihren gewöhnlichen Aufenthalt im Ausland. Die Befreiung wurde zuständig erteilt."
    (waiverRules r (waiver (.stateless .yes))),
  demo "STATE-DOES-NOT-ISSUE" "Die Behörden des Heimatstaats stellen keine Ehefähigkeitszeugnisse im Sinne des Absatzes 1 aus."
    (waiverRules r (waiver (.citizen "Heimatstaat H" .no .no))),
  demo "EXCEPTIONAL-CASE" "Trotz im Heimatstaat grundsätzlich bestehender Zeugnisausstellung liegt ein besonderer Fall vor."
    (waiverRules r (waiver (.citizen "Heimatstaat H" .yes .yes))),
  demo "WAIVER-EXPIRED" "Die geplante Eheschließung liegt außerhalb der Sechsmonatsdauer der Befreiung."
    (waiverRules {r with weddingDate := firstExcluded} (waiver (.stateless .yes)))]

end Examples

def package : Package :=
  ⟨"marriage-eligibility-certificates", "Ehefähigkeitszeugnis und Befreiung (§ 1309 BGB)", Examples.cases⟩

end GermanLegalLean.BGB.MarriageEligibilityCertificates
