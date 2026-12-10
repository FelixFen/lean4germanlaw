import GermanLegalLean.Statutes.HGB.CompanyRegister

namespace GermanLegalLean.HGB.InterEmployerHiringRestraints

open BGB.AvoidanceGrounds (Moment Observation)

abbrev withdrawalSource := "hgb.75f.1.either-party-may-withdraw"
abbrev processSource := "hgb.75f.2.no-action-or-defence"

inductive Restraint where
  | noHire | conditionalHire (condition : String) | noSolicitation | other
  deriving Repr

inductive Reliance where
  | action | penaltyAction | defence | independentLegalClaim
  deriving Repr

structure Review where
  assessment : CompanyRegister.Assessment
  promisingEmployer : String
  otherEmployer : String
  worker : String
  employedBy : String
  employedNowOrPreviously : Evidence
  agreedBetweenEmployers : Evidence
  restriction : Restraint
  ancillary : Evidence
  specialTrust : Evidence
  particularNeedForProtection : Evidence
  undertakingAgainstUnfairSolicitation : Evidence
  partyInvoking : String
  reliance : Reliance
  inJointDistribution : Evidence
  cooperationEnded : Observation
  exceptionalExtendedProtection : Evidence
  deriving Repr

def Review.scope (r : Review) : Guard := .all [r.assessment.scope withdrawalSource,
  .check "Zwei verschiedene Arbeitgeber vereinbarten die Abrede über einen bestimmten Arbeitnehmer des anderen"
    (!r.promisingEmployer.isEmpty && !r.otherEmployer.isEmpty && r.promisingEmployer != r.otherEmployer &&
      !r.worker.isEmpty && r.employedBy == r.otherEmployer),
  .fact "Der Arbeitnehmer steht oder stand bei diesem anderen Arbeitgeber im Dienst"
    r.employedNowOrPreviously [withdrawalSource],
  .fact "Die Arbeitgeber vereinbarten die konkrete Beschränkung" r.agreedBetweenEmployers [withdrawalSource]]

def Review.hiringBar (r : Review) : Guard := .all [r.scope,
  match r.restriction with
  | .noHire => .top
  | .conditionalHire condition => .check "Eine bestimmte Einstellungsbedingung ist vereinbart" (!condition.isEmpty)
  | .noSolicitation =>
    .deny (.any [
      .fact "Eine Unterlassungserklärung sichert das Verbot einer unlauteren Abwerbung"
        r.undertakingAgainstUnfairSolicitation [processSource],
      .all [.fact "Das Abwerbeverbot ist Nebenbestimmung" r.ancillary [processSource],
        .any [.fact "Besonderes Vertrauensverhältnis rechtfertigt den Abwerbeschutz" r.specialTrust [processSource],
          .fact "Besondere Schutzbedürftigkeit rechtfertigt die Nebenbestimmung"
            r.particularNeedForProtection [processSource]]]])
  | .other => .bottom]

def Review.party (r : Review) : Guard := .check "Eine Vertragspartei macht die Rechtsfolge geltend"
  (r.partyInvoking == r.promisingEmployer || r.partyInvoking == r.otherEmployer)

def Review.mayWithdraw (r : Review) : Guard := .all [r.hiringBar,r.party]

def Review.proceduralBar (r : Review) : Guard := .all [r.hiringBar,r.party,
  match r.reliance with
  | .action | .defence | .penaltyAction => .top
  | .independentLegalClaim => .bottom]

/-- Eigenständige zeitliche Grenze der Vertriebsnebenabrede nach I ZR 245/12.
    Über einen atypischen Nachschutz jenseits der zwei Jahre entschied der BGH nicht. -/
def Review.ordinaryAncillaryTermExceeded (r : Review) : Guard := .all [r.scope,
  match r.restriction with | .noSolicitation => .top | _ => .bottom,
  .fact "Das Abwerbeverbot ist Nebenbestimmung eines gemeinsamen Vertriebs" r.ancillary [processSource],
  .fact "Die Unternehmen unterhielten einen gemeinsamen Vertrieb" r.inJointDistribution [processSource],
  .deny (.fact "Atypische Umstände eines längeren Nachschutzes bedürfen gesonderter Prüfung"
    r.exceptionalExtendedProtection [processSource]),
  r.cooperationEnded.seen r.assessment.asOf "Der gemeinsame Vertrieb ist beendet" [processSource],
  match r.cooperationEnded.when? with
  | none => .fact "Das Ende der Zusammenarbeit ist offen" .unknown [processSource]
  | some stop =>
    match BGB.Deadlines.periodEnd stop.day .event (.years 2) with
    | .ok last => .check "Die streitige Abwerbung erfolgte nach Ablauf von zwei Jahren"
        (compare last.lastDay r.assessment.asOf.day == .lt)
    | .error _ => .fact "Die Frist ist ungeklärt" .unknown [processSource]]

end GermanLegalLean.HGB.InterEmployerHiringRestraints
