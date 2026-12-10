import GermanLegalLean.Statutes.HGB.PartnershipChallengeProcedure

namespace GermanLegalLean.HGB.PartnershipCompetition

open BGB.AvoidanceGrounds (Moment Observation)

abbrev tradingSource := "hgb.117.1.1.transactions-in-same-commercial-sector"
abbrev participationSource := "hgb.117.1.1.participation-as-personally-liable-partner"
abbrev knownParticipationSource := "hgb.117.2.1.deemed-consent-to-known-existing-participation"

structure Consent where
  partner : String
  activityId : String
  given : Observation
  stillEffective : Evidence
  deriving Repr

structure Situation where
  company : GeneralPartnership.Company
  member : PartnershipChallengeStanding.Membership
  consentRecords : List Consent
  consentsComplete : Evidence
  statutoryRestrictionApplies : Evidence
  deriving Repr

def Situation.asOf (s : Situation) : Moment := s.company.business.atTime

def Situation.scope (s : Situation) (activity : String) (when : Observation) (source : String) : Guard :=
  let event : PartnershipResolutionDefects.Resolution := ⟨s.company,activity,when,.no⟩
  .all [.check "Das Wettbewerbsereignis ist bezeichnet" (!activity.isEmpty),
    when.seen s.asOf "Das Wettbewerbsereignis ist bis zum Prüfzeitpunkt eingetreten" [source],
    .fact "Das gesetzliche Wettbewerbsverbot gilt für diese Beteiligung und Tätigkeit"
      s.statutoryRestrictionApplies [source],
    match when.when? with
    | none => .fact "Der Zeitpunkt der Tätigkeit ist ungeklärt" .unknown [source]
    | some time =>
      let atAct := { s.company with business := { s.company.business with atTime := time } }
      .all [atAct.isGeneralPartnership,
        .check "Der handelnde Gesellschafter gehört zum maßgeblichen Mitgliederbestand"
          (atAct.partners.any (·.id == s.member.holder)),
        s.member.atTime event time source]]

def Situation.otherPartners (s : Situation) : List String :=
  (s.company.partners.map GeneralPartnership.Partner.id).filter (· != s.member.holder)

def Situation.actualConsent (s : Situation) (activity : String) (atAct : Observation) (source : String) : Guard :=
  match atAct.when? with
  | none => .fact "Der maßgebliche Zeitpunkt für die Einwilligung steht nicht fest" .unknown [source]
  | some time => .all (s.otherPartners.map fun id =>
    let available := (s.consentRecords.filter fun c => c.partner == id && c.activityId == activity).map fun c =>
      .all [c.given.seen time "Der andere Gesellschafter hat vor der konkreten Tätigkeit eingewilligt" [source],
        .fact "Die Einwilligung gilt für die konkrete Tätigkeit fort" c.stillEffective [source]]
    if s.consentsComplete == .yes then .any available
    else .any (available ++ [.fact "Die Einwilligungen sind nicht vollständig ermittelt" .unknown [source]]))

structure Trade where
  id : String
  concluded : Observation
  withinCompanySector : Evidence
  deriving Repr

def Trade.prohibited (t : Trade) (s : Situation) : Guard := .all [
  s.scope t.id t.concluded tradingSource,
  .fact "Das konkrete Geschäft gehört zum Handelszweig der Gesellschaft" t.withinCompanySector [tradingSource],
  .deny (s.actualConsent t.id t.concluded tradingSource)]

structure KnowledgeAtFormation where
  partner : String
  participationId : String
  known : Observation
  deriving Repr

structure FormationConsent where
  members : List String
  rosterComplete : Evidence
  historyComplete : Evidence
  knowledge : List KnowledgeAtFormation
  expresslyAgreedAbandonment : Evidence
  deriving Repr

structure Participation where
  id : String
  otherCompanyId : String
  atIssue : Observation
  originallyJoined : Observation
  personallyLiableAtIssue : Evidence
  personallyLiableAtFormation : Evidence
  sameKindOfCompany : Evidence
  sameContinuingParticipation : Evidence
  formation : FormationConsent
  deriving Repr

def Participation.deemedConsent (p : Participation) (s : Situation) : Guard :=
  let found := s.company.partnershipAgreement
  let others := p.formation.members.filter (· != s.member.holder)
  .all [s.scope p.id p.atIssue knownParticipationSource,
    found.seen s.asOf "Der ursprüngliche Gesellschaftsvertrag ist bestimmt" [knownParticipationSource],
    p.originallyJoined.seen s.asOf "Der Beginn der anderen Beteiligung ist bestimmt" [knownParticipationSource],
    PartnershipChallengeProcedure.ordered p.originallyJoined found knownParticipationSource,
    PartnershipChallengeProcedure.ordered found p.atIssue knownParticipationSource,
    .check "Die bezeichnete andere Gesellschaft ist von der eigenen zu unterscheiden"
      (!p.otherCompanyId.isEmpty && p.otherCompanyId != s.company.business.business.id),
    .fact "Die damalige Beteiligung war eine persönlich haftende Gesellschafterstellung"
      p.personallyLiableAtFormation [knownParticipationSource],
    .fact "Die Kenntnis betrifft dieselbe fortdauernde Beteiligung"
      p.sameContinuingParticipation [knownParticipationSource],
    .fact "Der ursprüngliche Gesellschafterbestand ist vollständig ermittelt" p.formation.rosterComplete [knownParticipationSource],
    .check "Mitgesellschafter und betroffener Gesellschafter sind als Gründer eindeutig bezeichnet"
      (!others.isEmpty && p.formation.members.contains s.member.holder &&
        p.formation.members.eraseDups.length == p.formation.members.length),
    .deny (.fact "Die Aufgabe der anderen Beteiligung wurde ausdrücklich vereinbart"
      p.formation.expresslyAgreedAbandonment [knownParticipationSource]),
    match found.when? with
    | none => .fact "Der Zeitpunkt der Eingehung der Gesellschaft ist ungeklärt" .unknown [knownParticipationSource]
    | some time => .all (others.map fun partner =>
      let relevant := (p.formation.knowledge.filter fun k => k.partner == partner && k.participationId == p.id).map
        fun k => k.known.seen time "Der ursprüngliche Mitgesellschafter kannte die konkrete Beteiligung bei Eingehung"
          [knownParticipationSource]
      if p.formation.historyComplete == .yes then .any relevant
      else .any (relevant ++ [.fact "Die damalige Kenntnis des Mitgesellschafters ist nicht vollständig ermittelt"
        .unknown [knownParticipationSource]]))]

def Participation.prohibited (p : Participation) (s : Situation) : Guard := .all [
  s.scope p.id p.atIssue participationSource,
  .check "Die andere Gesellschaft ist bestimmt und von der eigenen verschieden"
    (!p.otherCompanyId.isEmpty && p.otherCompanyId != s.company.business.business.id),
  .fact "Die andere Gesellschaft ist gleichartig" p.sameKindOfCompany [participationSource],
  .fact "Der Gesellschafter haftet in der anderen Gesellschaft persönlich" p.personallyLiableAtIssue [participationSource],
  .deny (.any [s.actualConsent p.id p.atIssue participationSource,p.deemedConsent s])]

end GermanLegalLean.HGB.PartnershipCompetition
