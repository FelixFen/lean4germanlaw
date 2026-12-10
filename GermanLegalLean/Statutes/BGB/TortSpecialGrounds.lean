import GermanLegalLean.Statutes.BGB.TortFoundations

namespace GermanLegalLean.BGB.TortSpecialGrounds

open TortFoundations
open SuretyAgreement (fact gap)
open PerformanceBreach (Occurrence)

structure CreditCommunication where
  incident : IncidentKey
  statement : String
  audience : String
  assertedOrDisseminatedThisFactualStatement : Evidence := .unknown
  thisStatementIsFalse : Evidence := .unknown
  aptToEndangerCredit : Evidence := .unknown
  aptToHarmLivelihoodOrAdvancement : Evidence := .unknown
  lossCausedByThisConcreteStatement : Evidence := .unknown
  deriving Repr

def CreditCommunication.base (communication : CreditCommunication) (harm : Harm) (asOf : Tick) : Guard :=
  if communication.incident != harm.key || communication.statement.isEmpty || communication.audience.isEmpty then
    gap falseCreditSource "Die konkret behauptete oder verbreitete Tatsache und ihr Empfänger sind bezeichnet"
  else .all [harm.established asOf falseCreditSource,
    fact falseCreditSource "Es wurde die konkret bezeichnete Tatsachenbehauptung aufgestellt oder verbreitet"
      communication.assertedOrDisseminatedThisFactualStatement,
    fact falseCreditSource "Die erfasste Tatsachenbehauptung ist unwahr" communication.thisStatementIsFalse,
    .any [fact falseCreditSource "Die erfasste Tatsache ist geeignet, den Kredit zu gefährden" communication.aptToEndangerCredit,
      fact falseCreditSource "Die Tatsache ist für sonstige Nachteile beim Erwerb oder Fortkommen geeignet"
        communication.aptToHarmLivelihoodOrAdvancement],
    fact falseCreditSource "Der konkrete Schaden beruht auf der Behauptung oder Verbreitung gerade dieser Tatsache"
      communication.lossCausedByThisConcreteStatement]

structure SpeakerKnowledge where
  incident : IncidentKey
  statement : String
  audience : String
  assessedAt : Tick
  actuallyKnewFalsity : Evidence := .unknown
  legallyShouldHaveKnownFalsity : Evidence := .unknown
  deriving Repr

def SpeakerKnowledge.applies (known : SpeakerKnowledge) (communication : CreditCommunication) (harm : Harm)
    (source : String) (chooseActualKnowledge : Bool) : Guard :=
  if known.incident != harm.key || known.statement != communication.statement || known.audience != communication.audience ||
      known.assessedAt != harm.conduct.atTime then
    gap source "Kenntnisprüfung gerade des Mitteilenden über die Unwahrheit dieser Äußerung zur Zeit ihrer Mitteilung"
  else if chooseActualKnowledge then fact source "Der Mitteilende wusste, dass diese konkrete Tatsache unwahr ist" known.actuallyKnewFalsity
  else fact source "Der Mitteilende musste die Unwahrheit nach rechtlicher Beurteilung kennen" known.legallyShouldHaveKnownFalsity

structure LegitimateInterests where
  incident : IncidentKey
  statement : String
  audience : String
  legallyQualifiesAsCommunication : Evidence := .unknown
  speakerHasLegitimateInterestInThisCommunication : Evidence := .unknown
  recipientHasLegitimateInterestInThisCommunication : Evidence := .unknown
  deriving Repr

def LegitimateInterests.excludes (interests : LegitimateInterests) (communication : CreditCommunication) (harm : Harm)
    (known : SpeakerKnowledge) : Guard :=
  if interests.incident != harm.key || interests.statement != communication.statement || interests.audience != communication.audience then
    gap legitimateInterestSource "Berechtigtes Interesse an genau dieser Mitteilung und beteiligten Person"
  else .all [
    fact legitimateInterestSource "Der konkrete Vorgang ist als Mitteilung rechtlich eingeordnet" interests.legallyQualifiesAsCommunication,
    .deny (known.applies communication harm legitimateInterestSource true),
    .any [fact legitimateInterestSource "Der Mitteilende hat ein berechtigtes Interesse an dieser Mitteilung"
        interests.speakerHasLegitimateInterestInThisCommunication,
      fact legitimateInterestSource "Der Empfänger hat ein berechtigtes Interesse an dieser Mitteilung"
        interests.recipientHasLegitimateInterestInThisCommunication]]

structure CreditClaim where
  harm : Harm
  communication : CreditCommunication
  knowledge : SpeakerKnowledge
  interests : LegitimateInterests
  deriving Repr

def CreditClaim.knowing (claim : CreditClaim) (asOf : Tick) : Guard :=
  .all [claim.communication.base claim.harm asOf,
    claim.knowledge.applies claim.communication claim.harm falseCreditSource true]

def CreditClaim.oughtToKnow (claim : CreditClaim) (asOf : Tick) : Guard :=
  .all [claim.communication.base claim.harm asOf,
    claim.knowledge.applies claim.communication claim.harm constructiveKnowledgeSource false]

def CreditClaim.privileged (claim : CreditClaim) (asOf : Tick) : Guard :=
  .all [claim.communication.base claim.harm asOf,claim.interests.excludes claim.communication claim.harm claim.knowledge]

def CreditClaim.compensation (claim : CreditClaim) (asOf : Tick) : Guard :=
  .all [.any [claim.knowing asOf,claim.oughtToKnow asOf],.deny (claim.privileged asOf)]

inductive Inducement where
  | deception | threat | abuseOfDependency
  deriving BEq, Repr

inductive SexualActRelation where | performed | tolerated
  deriving BEq, Repr

structure SexualAutonomyClaim where
  harm : Harm
  incident : IncidentKey
  act : Occurrence
  mode : SexualActRelation
  concreteActByOrToleratedByInjuredPersonQualifies : Evidence := .unknown
  deceitCausedThisAct : Evidence := .unknown
  threatCausedThisAct : Evidence := .unknown
  abuseOfDependencyCausedThisAct : Evidence := .unknown
  damageFollowsFromThatAct : Evidence := .unknown
  deriving Repr

def SexualAutonomyClaim.qualified (claim : SexualAutonomyClaim) (inducement : Inducement) (asOf : Tick) : Guard :=
  if claim.incident != claim.harm.key then gap sexualAutonomySource "Konkret betroffene Person und ihr eigener Schaden aus der Handlung"
  else
    let (label, proof) := match inducement with
      | .deception => ("Hinterlist",claim.deceitCausedThisAct)
      | .threat => ("Drohung",claim.threatCausedThisAct)
      | .abuseOfDependency => ("Missbrauch eines Abhängigkeitsverhältnisses",claim.abuseOfDependencyCausedThisAct)
    .all [claim.harm.established asOf sexualAutonomySource,
      claim.act.observed asOf (match claim.mode with
        | .performed => "Die konkret vorgenommene Handlung ist dokumentiert"
        | .tolerated => "Die konkret geduldete Handlung ist dokumentiert") [sexualAutonomySource],
      .check "Einwirkung, betroffene Handlung und Schaden sind zeitlich zugeordnet"
        (claim.harm.conduct.atTime ≤ claim.act.atTime && claim.act.atTime ≤ claim.harm.damage.atTime),
      fact sexualAutonomySource "Vornahme oder Duldung ist dem Betroffenen und dem gesetzlichen Tatbestand zuzuordnen"
        claim.concreteActByOrToleratedByInjuredPersonQualifies,
      fact sexualAutonomySource ("Die konkrete Handlung wurde herbeigeführt durch " ++ label) proof,
      fact sexualAutonomySource "Der konkrete Schaden folgt aus der beeinflussten Handlung" claim.damageFollowsFromThatAct]

def SexualAutonomyClaim.compensation (claim : SexualAutonomyClaim) (asOf : Tick) : Guard :=
  .any [claim.qualified .deception asOf,claim.qualified .threat asOf,claim.qualified .abuseOfDependency asOf]

structure ImmoralDamageClaim where
  harm : Harm
  incident : IncidentKey
  mannerContraryToGoodMorals : Evidence := .unknown
  intent : Fault
  deriving Repr

def ImmoralDamageClaim.objective (claim : ImmoralDamageClaim) (asOf : Tick) : Guard :=
  if claim.incident != claim.harm.key then gap immoralDamageSource "Sittenwidrige Art der Herbeiführung gerade dieses Schadens"
  else .all [claim.harm.established asOf immoralDamageSource,
    fact immoralDamageSource "Die Art der konkreten Schadenszufügung verstößt gegen die guten Sitten" claim.mannerContraryToGoodMorals]

def ImmoralDamageClaim.compensation (claim : ImmoralDamageClaim) (asOf : Tick) : Guard :=
  .all [claim.objective asOf,claim.intent.applies claim.harm .damage .intent immoralDamageSource]

inductive TortGround where
  | right (harm : Harm) (injury : RightInjury) (fault : Fault)
  | protectiveLaw (harm : Harm) (breach : ProtectiveLawBreach) (fault : Fault)
  | credit (claim : CreditClaim)
  | sexualAutonomy (claim : SexualAutonomyClaim)
  | immoralDamage (claim : ImmoralDamageClaim)
  deriving Repr

def TortGround.harm : TortGround → Harm
  | .right harm .. | .protectiveLaw harm .. => harm
  | .credit claim => claim.harm
  | .sexualAutonomy claim => claim.harm
  | .immoralDamage claim => claim.harm

def TortGround.established : TortGround → Tick → Guard
  | .right harm injury fault,time => rightInfringement harm injury fault time
  | .protectiveLaw harm breach fault,time => breach.compensation harm fault time
  | .credit claim,time => claim.compensation time
  | .sexualAutonomy claim,time => claim.compensation time
  | .immoralDamage claim,time => claim.compensation time

def TortGround.beforeAccountability : TortGround → Tick → Guard
  | .right harm injury _,time => .all [harm.established time rightsSource,injury.applies harm time]
  | .protectiveLaw harm breach _,time => .all [harm.established time protectiveLawSource,breach.violationApplies harm time]
  | ground,time => ground.established time

def TortGround.withAttributedNegligence : TortGround → Tick → Guard
  | .immoralDamage _,_ => .bottom
  | .credit claim,time => .all [claim.oughtToKnow time,.deny (claim.privileged time)]
  | ground,time => ground.beforeAccountability time

end GermanLegalLean.BGB.TortSpecialGrounds
