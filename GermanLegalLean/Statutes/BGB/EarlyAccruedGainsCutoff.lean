import GermanLegalLean.Statutes.BGB.AccruedGainsValuation
import GermanLegalLean.Statutes.BGB.EarlyAccruedGains

namespace GermanLegalLean.BGB.EarlyAccruedGainsCutoff

open FamilySupport MaritalPropertyAdministration AccruedGainsValuation EarlyAccruedGains

abbrev gainCutoffSource := "bgb.1387.1.use-time-of-application-for-gain-calculation"
abbrev amountCutoffSource := "bgb.1387.1.use-time-of-application-for-claim-amount"

structure CutoffReview where
  basis : Review
  filing : Filing
  decision : FinalOrder
  bindingDeterminationOfThisFilingAsRelevant : Evidence := .unknown
  deriving Repr

def CutoffReview.applicableFiling (r : CutoffReview) (source : String) : Guard :=
  let c := r.basis.context
  .all [r.filing.bound c source c.regime.marriage.asOf,
    .any [
      .all [.check "Die Voraussetzungen wurden zum Zeitpunkt dieser Antragstellung geprüft"
          (r.filing.filed.time == some c.currentAssessment),
        match r.filing.kind with
        | .equalizationUponEarlyDissolution => r.basis.earlySettlement
        | .earlyDissolutionOnly => r.basis.earlyDissolution],
      fact source "Eine bindende gerichtliche Feststellung ordnet gerade diese Antragstellung als maßgeblich nach § 1387 zu"
        r.bindingDeterminationOfThisFilingAsRelevant]]

def CutoffReview.stichtag (r : CutoffReview) (s : Schedule) (source : String) : Guard :=
  let c := r.basis.context
  .all [r.applicableFiling source,s.start source,
    r.decision.terminates r.filing c,
    s.termination.equalizationApplies s.regime,
    .check "Rechenakte und Aufhebungsverfahren betreffen dieselbe Ehe, dasselbe beendende Verfahren und denselben Beobachtungszeitraum"
      (s.scope.marriage == c.regime.marriage.marriage && s.regime.marriage.asOf == c.regime.marriage.asOf &&
        s.termination.docket == r.decision.order),
    (match s.termination.ended.time,r.decision.final.time with
    | some inactiveAt,some finalAt => .check "Rechtskraft und beendendes Ereignis haben dieselbe ermittelte Zeitmarke"
        (inactiveAt == finalAt)
    | _,_ => gap source "Rechtskraftzeitpunkt und Ende des Güterstands sind für dieselbe Berechnung festgestellt"),
    match r.filing.filed.time with
    | some filedAt => .all [
      .check "Der bezeichnete Antrag ist seit Eintritt in diesen Güterstand gestellt" (s.entryAt ≤ filedAt),
      let contradicted := fact source "Ein anderweitig belegter Berechnungsstichtag widerspricht der maßgeblichen Antragstellung" .disputed
      match s.cutoff with
      | .earlyApplication candidate e =>
        if e == .no || e == .disputed || (e == .yes && candidate != filedAt) then contradicted else .top
      | .divorceProceeding _ .yes | .divorceProceeding _ .disputed
      | .termination .yes | .termination .disputed | .disputed => contradicted
      | _ => .top]
    | none => gap source "Der Zeitpunkt des rechtlich maßgeblichen Antrags ist festgestellt"]

def CutoffReview.effectiveSchedule (r : CutoffReview) (s : Schedule) : Option Schedule := do
  if !(r.stichtag s gainCutoffSource).established then none else
    let filedAt ← r.filing.filed.time
    return {s with cutoff := .earlyApplication filedAt .yes}

def CutoffReview.rules (r : CutoffReview) (s : Schedule) : List (Branch String) :=
  let subject := r.basis.context.subject ++ " / " ++ r.filing.application ++ " / " ++ s.scope.person
  [emit "vorzeitiger-zugewinn-zum-antragsstichtag" subject
    "Die Berechnung des Zugewinns knüpft für die gerichtlich aufgehobene Gemeinschaft an die Stellung des bezeichneten Antrags an."
    [gainCutoffSource] (r.stichtag s gainCutoffSource) r.filing.filed.time,
   emit "hoehe-des-vorzeitigen-ausgleichs-zum-antragsstichtag" subject
    "Für die Höhe der Ausgleichsforderung ist die Antragstellung der Berechnungsstichtag."
    [amountCutoffSource] (r.stichtag s amountCutoffSource) r.filing.filed.time]

end GermanLegalLean.BGB.EarlyAccruedGainsCutoff
