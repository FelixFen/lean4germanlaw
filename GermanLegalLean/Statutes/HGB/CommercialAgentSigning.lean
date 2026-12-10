import GermanLegalLean.Statutes.HGB.CommercialAuthority

namespace GermanLegalLean.HGB.CommercialAgentSigning

abbrev noProcurationSource := "hgb.57.1.avoid-procuration-indication"
abbrev representativeSource := "hgb.57.1.use-representative-indication"

structure Review where
  authority : CommercialAuthority.Review
  writtenSignature : Evidence
  signedName : String
  indicatesProcuration : Evidence
  indicatesOrdinaryAuthority : Evidence
  identifiablePrincipal : Evidence
  deriving Repr

def Review.scope (r : Review) (source : String) : Guard := .all [
  r.authority.scope,
  .fact "Eine schriftliche Zeichnung durch den Bevollmächtigten liegt vor" r.writtenSignature [source],
  .check "Die Unterschrift stammt vom bezeichneten Bevollmächtigten" (r.signedName == r.authority.agent)]

def Review.omitsProcurationIndicator (r : Review) : Guard := .all [
  r.scope noProcurationSource,
  .deny (.fact "Ein Zusatz deutet auf Prokura hin" r.indicatesProcuration [noProcurationSource])]

def Review.identifiesOrdinaryAuthority (r : Review) : Guard := .all [
  r.scope representativeSource,
  .fact "Ein Zusatz drückt das tatsächlich ausgeübte Vollmachtsverhältnis aus"
    r.indicatesOrdinaryAuthority [representativeSource]]

def Review.properlySigned (r : Review) : Guard :=
  .all [r.omitsProcurationIndicator, r.identifiesOrdinaryAuthority]

def Review.attributableDespiteSigningDefect (r : Review) : Guard := .all [
  r.scope representativeSource,
  .deny r.properlySigned,
  r.authority.authorisedTowardsThirdParty,
  .fact "Das Handeln für den konkreten Vertretenen ergibt sich aus der Erklärung oder den Umständen"
    r.identifiablePrincipal [representativeSource]]

end GermanLegalLean.HGB.CommercialAgentSigning
