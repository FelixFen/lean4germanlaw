import GermanLegalLean.Statutes.HGB.PartnershipResolutionDefects

namespace GermanLegalLean.HGB.PartnershipChallengeStanding

open BGB.AvoidanceGrounds (Moment Observation)

abbrev standingSource := "hgb.111.1.1.membership-at-adoption-or-succession"
abbrev interestSource := "hgb.111.2.1.former-partner-retains-legitimate-interest"

structure Membership where
  holder : String
  companyId : String
  joined : Observation
  left : Observation
  deriving Repr

def Membership.matches (m : Membership) (r : PartnershipResolutionDefects.Resolution) : Guard :=
  .check "Die bezeichnete Mitgliedschaft gehört zu dieser Gesellschaft"
    (!m.holder.isEmpty && m.companyId == r.company.business.business.id)

def Membership.atTime (m : Membership) (r : PartnershipResolutionDefects.Resolution)
    (time : Moment) (source : String) : Guard := .all [
  m.matches r,
  m.joined.seen time "Die bezeichnete Person war der Gesellschaft bereits beigetreten" [source],
  .deny (m.left.seen time "Die bezeichnete Mitgliedschaft war bereits beendet" [source])]

structure Succession where
  predecessor : Membership
  successor : String
  becameEffective : Observation
  provedForParticipation : Evidence
  deriving Repr

structure Review where
  resolution : PartnershipResolutionDefects.Resolution
  claimant : Membership
  succession : Option Succession
  legitimateInterest : Evidence
  deriving Repr

def Review.historicalLink (r : Review) : Guard :=
  match r.resolution.adopted.when? with
  | none => .fact "Mitgliedschaft im Zeitpunkt der Beschlussfassung ist ungeklärt" .unknown [standingSource]
  | some adopted =>
    let current := r.resolution.company.business.atTime
    .any [
      r.claimant.atTime r.resolution adopted standingSource,
      match r.succession with
      | none => .bottom
      | some s => .all [
        r.claimant.matches r.resolution,
        s.predecessor.atTime r.resolution adopted standingSource,
        .check "Rechtsvorgänger und Anspruchsteller sind verschiedene Personen und die Nachfolge betrifft den Anspruchsteller"
          (s.predecessor.holder != r.claimant.holder && s.successor == r.claimant.holder),
        s.becameEffective.seen current "Die Nachfolge in die Mitgliedschaft ist wirksam geworden" [standingSource],
        .fact "Die konkrete Rechtsnachfolge betrifft gerade die zum Beschluss gehörige Beteiligung"
          s.provedForParticipation [standingSource],
        match s.becameEffective.when? with
        | some time => .all [
          .check "Der Übergang der Beteiligung liegt bei oder nach der Beschlussfassung" (adopted.noLaterThan time),
          r.claimant.atTime r.resolution time standingSource]
        | none => .fact "Der Zeitpunkt der Rechtsnachfolge ist ungeklärt" .unknown [standingSource]]]

def Review.currentPartnerMayChallenge (r : Review) : Guard := .all [
  r.resolution.inStatutoryRegime standingSource,
  r.historicalLink,
  r.claimant.atTime r.resolution r.resolution.company.business.atTime standingSource]

def Review.formerPartnerRetainsInterest (r : Review) : Guard := .all [
  r.resolution.inStatutoryRegime interestSource,
  r.historicalLink,
  r.claimant.left.seen r.resolution.company.business.atTime "Die Mitgliedschaft ist bis zum Prüfzeitpunkt beendet"
    [interestSource],
  match r.resolution.adopted.when?, r.claimant.left.when? with
  | some adopted, some left => .check "Das Ausscheiden liegt zeitlich nach der Beschlussfassung"
    (!left.noLaterThan adopted)
  | _, _ => .fact "Zeitverhältnis zwischen Beschlussfassung und Ausscheiden ist ungeklärt" .unknown [interestSource],
  .fact "Der frühere Gesellschafter hat ein berechtigtes Interesse, den Rechtsstreit zu führen oder fortzuführen"
    r.legitimateInterest [interestSource]]

def Review.entitledToProceed (r : Review) : Guard :=
  .any [r.currentPartnerMayChallenge,r.formerPartnerRetainsInterest]

end GermanLegalLean.HGB.PartnershipChallengeStanding
