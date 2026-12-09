import GermanLegalLean.Core

namespace GermanLegalLean

inductive Profile where
  | baseline | hypotheticalObligation
  deriving BEq, DecidableEq, Repr

def Profile.id : Profile → String
  | .baseline => "grundprofil"
  | .hypotheticalObligation => "experiment-zusatzpflicht-nachteilig"

/-- Die Fallakte trennt die juristische Beurteilung einer abtrennbaren
    Zusatzpflicht von allen anderen Nachteilen. Das Experiment setzt
    ausschließlich die erstgenannte Beurteilung für bezeichnete Fälle um. -/
structure AdvantageFacts where
  solelyLegalAdvantage : Evidence := .unknown
  hypotheticalCollateralObligation : Evidence := .no
  deriving Repr

def AdvantageFacts.guard (f : AdvantageFacts) (profile : Profile) : Guard :=
  let sources := ["bgb.107.1.consent-required"]
  let assessment := Guard.fact "Lediglich rechtlicher Vorteil (vorgegebene Beurteilung)"
    f.solelyLegalAdvantage sources
  match profile with
  | .baseline => assessment
  | .hypotheticalObligation =>
    .all [assessment, .deny (.all [
      .fact "Im Experiment bezeichnete abtrennbare Zusatzpflicht vorgegeben"
        f.hypotheticalCollateralObligation sources,
      .assumed "Fiktives Profil behandelt die bezeichnete Zusatzpflicht als Rechtsnachteil"
        true sources])]

end GermanLegalLean
