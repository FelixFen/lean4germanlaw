import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.StGB.OmissionAgencyAndParliament

open BGB (Branch Package PackageCase)

abbrev omissionSource := "stgb.13.1.1.omission-requires-guarantor-duty-and-equivalence"
abbrev omissionMitigationSource := "stgb.13.2.1.omission-may-be-mitigated"
abbrev organSource := "stgb.14.1.1.1.organ-of-legal-person"
abbrev partnerSource := "stgb.14.1.1.2.representative-partner"
abbrev legalRepresentativeSource := "stgb.14.1.1.3.legal-representative"
abbrev representativeRuleSource := "stgb.14.1.1.personal-marks-of-represented-apply-to-representative"
abbrev managerSource := "stgb.14.2.1.1.commissioned-business-manager"
abbrev delegateSource := "stgb.14.2.1.2.expressly-commissioned-delegate"
abbrev enterpriseSource := "stgb.14.2.2.enterprise-equals-business"
abbrev publicBodySource := "stgb.14.2.3.public-administration-analogous"
abbrev invalidAppointmentSource := "stgb.14.3.1.invalid-appointment-irrelevant"
abbrev indemnitySource := "stgb.36.1.parliamentary-indemnity"
abbrev defamationSource := "stgb.36.2.no-indemnity-for-defamatory-insults"
abbrev reportsSource := "stgb.37.1.truthful-reports-of-public-sessions"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]

/-! ## § 13 Begehen durch Unterlassen -/

structure Omission where
  person : String
  offence : String
  resultBelongsToOffence : Evidence := .unknown
  failedToAvert : Evidence := .unknown
  legallyResponsible : Evidence := .unknown
  equivalentToAction : Evidence := .unknown
  deriving Repr

def Omission.subject (o : Omission) : String := o.person ++ " · " ++ o.offence

def Omission.liable (o : Omission) : Guard := .all [
  .check "Unterlassender und Straftatbestand sind bezeichnet" (!o.person.isEmpty && !o.offence.isEmpty),
  fact omissionSource "Der nicht abgewendete Erfolg gehört zum Tatbestand des Strafgesetzes" o.resultBelongsToOffence,
  fact omissionSource "Der Täter unterlässt es, den Erfolg abzuwenden" o.failedToAvert,
  fact omissionSource "Der Täter hat rechtlich dafür einzustehen, dass der Erfolg nicht eintritt" o.legallyResponsible,
  fact omissionSource "Das Unterlassen entspricht der Verwirklichung des Tatbestands durch ein Tun" o.equivalentToAction]

/-! ## § 14 Handeln für einen anderen -/

inductive Role where
  | organ | partner | legalRepresentative | manager | delegate | other
  deriving BEq, DecidableEq, Repr

def Role.source : Role → String
  | .organ => organSource
  | .partner => partnerSource
  | .legalRepresentative => legalRepresentativeSource
  | .manager => managerSource
  | .delegate => delegateSource
  | .other => representativeRuleSource

def Role.label : Role → String
  | .organ => "Der Handelnde ist vertretungsberechtigtes Organ einer juristischen Person oder Mitglied eines solchen Organs"
  | .partner => "Der Handelnde ist vertretungsberechtigter Gesellschafter einer rechtsfähigen Personengesellschaft"
  | .legalRepresentative => "Der Handelnde ist gesetzlicher Vertreter eines anderen"
  | .manager => "Der Handelnde ist vom Inhaber oder einem sonst Befugten beauftragt, den Betrieb ganz oder zum Teil zu leiten"
  | .delegate => "Der Handelnde ist ausdrücklich beauftragt, in eigener Verantwortung Aufgaben des Betriebsinhabers wahrzunehmen"
  | .other => "Der Handelnde steht in einer von § 14 erfassten Stellung"

def Role.commissioned : Role → Bool
  | .manager | .delegate => true
  | _ => false

structure Agency where
  person : String
  offence : String
  role : Role
  roleEstablished : Evidence := .unknown
  actsInRole : Evidence := .unknown
  marksInPrincipal : Evidence := .unknown
  marksInAgent : Evidence := .unknown
  /-- Nach § 14 Abs. 3 ohne Einfluss auf das Ergebnis. -/
  appointmentValid : Evidence := .unknown
  enterprise : Bool := false
  publicAdministration : Bool := false
  deriving Repr

def Agency.subject (a : Agency) : String := a.person ++ " · " ++ a.offence

def Agency.extended (a : Agency) : Guard :=
  let rule := if a.role.commissioned then managerSource else representativeRuleSource
  .all [
    .check "Handelnder und Straftatbestand sind bezeichnet" (!a.person.isEmpty && !a.offence.isEmpty),
    .check "Die Stellung ist in § 14 Abs. 1 oder 2 genannt" (a.role != .other),
    fact a.role.source a.role.label a.roleEstablished,
    fact rule (if a.role.commissioned then "Der Handelnde handelt auf Grund dieses Auftrags"
      else "Der Handelnde handelt in dieser Eigenschaft") a.actsInRole,
    fact rule "Die strafbegründenden besonderen persönlichen Merkmale liegen beim Vertretenen oder Betriebsinhaber vor"
      a.marksInPrincipal,
    .deny (fact rule "Die Merkmale liegen beim Handelnden selbst vor" a.marksInAgent)]

/-! ## §§ 36, 37 Parlamentarische Äußerungen und Berichte -/

structure Statement where
  member : String
  inLegislativeBody : Evidence := .unknown
  voteOrStatementInBody : Evidence := .unknown
  defamatoryInsult : Evidence := .unknown
  deriving Repr

def Statement.indemnity (s : Statement) : Guard := .all [
  .check "Das Mitglied ist bezeichnet" !s.member.isEmpty,
  fact indemnitySource "Die Person ist Mitglied des Bundestages, der Bundesversammlung oder eines Landesgesetzgebungsorgans"
    s.inLegislativeBody,
  fact indemnitySource "Es geht um eine Abstimmung oder Äußerung in der Körperschaft oder einem ihrer Ausschüsse"
    s.voteOrStatementInBody,
  .deny (fact defamationSource "Die Äußerung ist eine verleumderische Beleidigung" s.defamatoryInsult)]

structure Report where
  author : String
  publicSession : Evidence := .unknown
  truthful : Evidence := .unknown
  deriving Repr

def Report.free (r : Report) : Guard := .all [
  .check "Der Berichterstatter ist bezeichnet" !r.author.isEmpty,
  fact reportsSource "Der Bericht betrifft eine öffentliche Sitzung einer in § 36 bezeichneten Körperschaft oder eines Ausschusses"
    r.publicSession,
  fact reportsSource "Der Bericht ist wahrheitsgetreu" r.truthful]

/-! ## Fallbefunde -/

def Omission.findings (o : Omission) : List (Branch String) :=
  [⟨"stgb-13-liable", [omissionSource], o.subject, "Der Unterlassende ist nach dem Strafgesetz strafbar", o.liable, none⟩,
   ⟨"stgb-13-mitigation", [omissionMitigationSource], o.subject,
     "Die Strafe kann nach § 49 Abs. 1 gemildert werden", o.liable, none⟩]

def Agency.findings (a : Agency) : List (Branch String) :=
  [⟨"stgb-14-extended", [a.role.source, representativeRuleSource, managerSource, enterpriseSource, publicBodySource,
      invalidAppointmentSource], a.subject,
     "Das Gesetz mit dem besonderen persönlichen Merkmal ist auch auf den Handelnden anzuwenden", a.extended, none⟩]

def Statement.findings (s : Statement) : List (Branch String) :=
  [⟨"stgb-36-indemnity", [indemnitySource, defamationSource], s.member,
     "Das Mitglied darf deswegen zu keiner Zeit außerhalb der Körperschaft zur Verantwortung gezogen werden",
     s.indemnity, none⟩]

def Report.findings (r : Report) : List (Branch String) :=
  [⟨"stgb-37-free", [reportsSource], r.author, "Der Bericht bleibt von jeder Verantwortlichkeit frei", r.free, none⟩]

namespace Examples

def lifeguard : Omission := ⟨"Lisa Brand","Totschlag durch Unterlassen",.yes,.yes,.yes,.yes⟩
def passerBy : Omission := { lifeguard with person := "Tom Weiß", legallyResponsible := .no }

def director : Agency :=
  { person := "Hanna Roth", offence := "Vorenthalten von Arbeitsentgelt (§ 266a Abs. 1)", role := .organ,
    roleEstablished := .yes, actsInRole := .yes, marksInPrincipal := .yes, marksInAgent := .no,
    appointmentValid := .yes }

def plantManager : Agency :=
  { director with person := "Erik Sand", role := .manager, enterprise := true }

theorem omission_requires_guarantor_duty_and_equivalence :
    lifeguard.liable.established ∧ passerBy.liable.established false ∧
    ({ lifeguard with equivalentToAction := .no } : Omission).liable.established false := by decide

theorem every_listed_role_extends_the_offence :
    director.extended.established ∧ plantManager.extended.established ∧
    ({ director with role := .partner } : Agency).extended.established ∧
    ({ director with role := .legalRepresentative } : Agency).extended.established ∧
    ({ plantManager with role := .delegate } : Agency).extended.established ∧
    ({ director with role := .other } : Agency).extended.established false := by decide

theorem acting_outside_the_role_or_without_principal_marks_is_not_covered :
    ({ director with actsInRole := .no } : Agency).extended.established false ∧
    ({ director with marksInPrincipal := .no } : Agency).extended.established false := by decide

theorem invalid_appointment_enterprise_and_public_body_do_not_change_the_result (a : Agency) (v : Evidence) (e p : Bool) :
    ({ a with appointmentValid := v, enterprise := e, publicAdministration := p } : Agency).extended = a.extended := rfl

def speech : Statement := ⟨"Abgeordnete Mai",.yes,.yes,.no⟩
def pressReport : Report := ⟨"Zeitung Nordblick",.yes,.yes⟩

theorem indemnity_covers_votes_and_statements_but_not_defamation :
    speech.indemnity.established ∧
    ({ speech with defamatoryInsult := .yes } : Statement).indemnity.established false ∧
    ({ speech with voteOrStatementInBody := .no } : Statement).indemnity.established false := by decide

theorem only_truthful_reports_of_public_sessions_are_free :
    pressReport.free.established ∧
    ({ pressReport with truthful := .no } : Report).free.established false ∧
    ({ pressReport with publicSession := .no } : Report).free.established false := by decide

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"stgb-" ++ id, description, findings, none, [],
    ["Garantenstellung, Entsprechung, Vertretungsstellung und Wahrheitstreue sind festgestellte Wertungen."]⟩

def cases : List PackageCase := [
  demo "13-lifeguard" "Die diensthabende Rettungsschwimmerin lässt einen Badegast ertrinken."
    lifeguard.findings,
  demo "13-passer-by" "Ein Spaziergänger ohne Einstandspflicht hilft nicht."
    passerBy.findings,
  demo "14-director" "Die Geschäftsführerin einer GmbH führt Sozialversicherungsbeiträge nicht ab."
    director.findings,
  demo "14-plant-manager" "Der beauftragte Werksleiter eines Unternehmens handelt auf Grund des Auftrags."
    plantManager.findings,
  demo "14-partner" "Ein vertretungsberechtigter Gesellschafter einer OHG handelt für die Gesellschaft."
    (Agency.findings { director with person := "Olaf Stein", role := .partner }),
  demo "14-legal-representative" "Die Mutter handelt als gesetzliche Vertreterin ihres Kindes."
    (Agency.findings { director with person := "Ina Vogt", role := .legalRepresentative }),
  demo "14-delegate" "Die Sicherheitsbeauftragte ist ausdrücklich mit Aufgaben des Inhabers in eigener Verantwortung betraut."
    (Agency.findings { plantManager with person := "Mia Korn", role := .delegate }),
  demo "14-invalid-appointment" "Die Bestellung der Geschäftsführerin ist unwirksam."
    (Agency.findings { director with appointmentValid := .no }),
  demo "14-private-capacity" "Die Geschäftsführerin handelt rein privat."
    (Agency.findings { director with actsInRole := .no }),
  demo "36-speech" "Eine Abgeordnete äußert sich im Plenum scharf über einen Minister."
    speech.findings,
  demo "36-defamation" "Die Äußerung im Plenum ist eine verleumderische Beleidigung."
    (Statement.findings { speech with defamatoryInsult := .yes }),
  demo "37-report" "Eine Zeitung berichtet wahrheitsgetreu über die öffentliche Sitzung."
    pressReport.findings,
  demo "37-distorted" "Der Bericht über die Sitzung ist entstellt."
    (Report.findings { pressReport with truthful := .no })
]

end Examples

def package : Package :=
  ⟨"omission-agency-and-parliament",
   "Unterlassen, Handeln für einen anderen und parlamentarische Äußerungen nach §§ 13, 14, 36, 37 StGB",Examples.cases⟩

end GermanLegalLean.StGB.OmissionAgencyAndParliament
