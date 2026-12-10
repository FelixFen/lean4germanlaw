import GermanLegalLean.Statutes.BGB.PostDivorceRanking

namespace GermanLegalLean.BGB.PostDivorceRankingCases

open PostDivorceRanking
open PostDivorceCare (ClaimKey Review)
open MarriageImpediments (Key)

private def spouses : Key := ⟨"Ehe R17","Sarah Lind","Can Jakob"⟩
private def court : DivorceRequirements.Case := ⟨spouses,"Scheidung K81","Familiengericht",100,850,.no,.yes⟩
private def parties : ClaimKey := ⟨spouses,court.proceeding,spouses.first,spouses.second,"Rang eines nachehelichen Unterhaltsanspruchs U2"⟩
private def petition : DivorceRequirements.Petition :=
  ⟨spouses,court.proceeding,"Scheidungsantrag A6",spouses.second,.known 240,.yes,.yes⟩
private def ruling : DivorceRequirements.Decision :=
  ⟨spouses,court.proceeding,court.familyCourt,petition.petition,"Scheidungsbeschluss R7",.known 315,.known 350,.yes,.unknown,.unknown⟩
private def assessed : Review := ⟨parties,court,petition,ruling,620,.yes⟩
private def formerName := parties.creditor
private def candidate (name : String) (role : Relation) : Candidate := ⟨name,parties.debtor,620,.yes,role⟩

private def oldMarriage : LongMarriage := ⟨spouses.marriage,.yes,.yes,.yes⟩
private def former : Candidate :=
  candidate formerName (.spouse ⟨spouses.marriage,true,.yes,[],.yes,oldMarriage⟩)
private def ordinaryFormer : Candidate := candidate formerName
  (.spouse ⟨spouses.marriage,true,.yes,[],.yes,{oldMarriage with durationLegallyLong := .no}⟩)
private def incompleteFormer : Candidate := candidate formerName
  (.spouse ⟨spouses.marriage,true,.yes,[],.unknown,{oldMarriage with durationLegallyLong := .no}⟩)
private def unresolvedDuration : Candidate := candidate formerName
  (.spouse ⟨spouses.marriage,true,.yes,[],.yes,{oldMarriage with
    lossOfOwnMaintenanceCapacityTakenIntoAccount := .no
    durationLegallyLong := .no}⟩)
private def spouseCare : CaregivingParent := ⟨"Gemeinschaftliches Kind P19",.yes,.no,.yes⟩
private def careDespiteShort : Candidate := candidate formerName
  (.spouse ⟨spouses.marriage,true,.yes,[spouseCare],.unknown,{oldMarriage with durationLegallyLong := .no}⟩)
private def otherParent := candidate "Betreuendes Elternteil C20" (.parentCare spouseCare)
private def minor := candidate "Minderjähriges Kind M7" (.child .yes ⟨17,.yes,.unknown,.unknown,.unknown⟩)
private def adultPrivileged := candidate "Volljähriges Kind G8" (.child .yes ⟨20,.yes,.yes,.yes,.yes⟩)
private def adultAgedOut := candidate "Volljähriges Kind J4" (.child .yes ⟨21,.yes,.yes,.yes,.yes⟩)
private def adultNoSchool := candidate "Volljähriges Kind E12" (.child .yes ⟨20,.yes,.yes,.yes,.no⟩)
private def unknownAge := candidate "Kind mit ungeklärtem Alter K5" (.child .yes ⟨18,.unknown,.yes,.yes,.yes⟩)
private def grandchild := candidate "Enkelkind F6" (.furtherDescendant 2 .yes)
private def parent := candidate "Elternteil D1" (.ascendant 1 .yes)
private def grandparent := candidate "Großelternteil A34" (.ascendant 2 .yes)
private def greatGrandparent := candidate "Urgroßelternteil Q37" (.ascendant 3 .yes)
private def ordered (list : List Candidate) : Ranking := ⟨list,.yes,.yes⟩
private def ageCases : Ranking := ordered [former,minor,adultPrivileged,adultAgedOut,adultNoSchool,unknownAge]
private def familyCases : Ranking := ordered [ordinaryFormer,otherParent,grandchild,parent,grandparent,greatGrandparent]
private def rivalRelatives : Ranking := ordered [former,otherParent,grandchild,parent,grandparent,greatGrandparent]
private def equalRank : Ranking := ordered [careDespiteShort,otherParent]
private def insufficientFacts : Ranking := ordered [incompleteFormer,grandchild]
private def durationNotExamined : Ranking := ordered [unresolvedDuration,grandchild]
private def claimsCanBePaid : Ranking := {ageCases with unableToProvideTheAggregateOfTheseCurrentClaimsLegallyEstablished := .no}
private def contradictoryChildRecord : Ranking := ordered [former,minor,{minor with
  legallyEntitledToMaintenanceFromThisDebtorAtThisTime := .no}]
private def otherSureChild : Ranking := {contradictoryChildRecord with candidates :=
  contradictoryChildRecord.candidates ++ [adultPrivileged]}
private def contradictoryTarget : Ranking := ordered [former,{former with
  legallyEntitledToMaintenanceFromThisDebtorAtThisTime := .no},minor,adultPrivileged]
private def unrelatedDebtor : Ranking := ordered [former,{minor with debtor := "Abweichender Unterhaltsverpflichteter"}]
private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

set_option maxRecDepth 43000
set_option maxHeartbeats 284000000

theorem children_before_and_after_the_age_and_school_boundaries :
    (ageCases.findRank minor.person assessed).2 = some .priorityChild ∧
    (ageCases.findRank adultPrivileged.person assessed).2 = some .priorityChild ∧
    (ageCases.findRank adultAgedOut.person assessed).2 = some .otherChild ∧
    (ageCases.findRank adultNoSchool.person assessed).2 = some .otherChild ∧
    (ageCases.precedence minor.person formerName assessed).established ∧
    (ageCases.precedence formerName adultAgedOut.person assessed).established ∧
    openGuard (ageCases.precedence unknownAge.person formerName assessed) :=
  by decide

theorem caregiving_and_long_marriage_can_independently_create_the_second_tier :
    (familyCases.findRank formerName assessed).2 = some .otherSpouse ∧
    (familyCases.precedence otherParent.person formerName assessed).established ∧
    (rivalRelatives.samePriority formerName otherParent.person assessed).established ∧
    (equalRank.samePriority formerName otherParent.person assessed).established ∧
    openGuard (insufficientFacts.precedence formerName grandchild.person assessed) ∧
    openGuard (durationNotExamined.precedence formerName grandchild.person assessed) :=
  by decide

theorem more_distant_ascendants_are_ordered_within_the_last_tier :
    (familyCases.findRank grandchild.person assessed).2 = some .descendant ∧
    (familyCases.findRank parent.person assessed).2 = some .parent ∧
    (familyCases.findRank grandparent.person assessed).2 = some (.ascendant 2) ∧
    (familyCases.findRank greatGrandparent.person assessed).2 = some (.ascendant 3) ∧
    ((familyCases.findRank grandparent.person assessed).2.any
      (fun a => (familyCases.findRank greatGrandparent.person assessed).2.any (a.precedes ·))) ∧
    (familyCases.precedence formerName grandchild.person assessed).established :=
  by decide

theorem conflicting_or_unrelated_claims_do_not_establish_multiple_current_creditors :
    (claimsCanBePaid.applies assessed).established false ∧ (unrelatedDebtor.applies assessed).established false ∧
    disputed (contradictoryChildRecord.applies assessed) ∧
    disputed (contradictoryTarget.applies assessed) ∧
    disputed (otherSureChild.precedence minor.person formerName assessed) ∧
    (otherSureChild.precedence adultPrivileged.person formerName assessed).established :=
  by decide

private def demo (name story : String) (results : List (Branch String)) : PackageCase := ⟨"RANG-" ++ name,story,results,some 620,[],[]⟩

def cases : List PackageCase := [
  demo "RANG-AELTERER-KINDER-UND-GESETZLICHE-GRENZE" "Minderjähriges Kind und privilegiertes volljähriges Kind stehen im ersten Rang. Mit Vollendung des 21. Lebensjahres oder fehlender allgemeiner Schulausbildung greift der erste Rang im geprüften Volljährigenfall nicht. Ungeklärtes Alter führt zu einem offenen Vergleich."
    (ageCases.rules assessed),
  demo "BETREUUNG-LANGE-EHE-UND-GLEICHER-RANG" "Ein Elternteil mit einschlägigem Betreuungsanspruch und ein früherer Ehegatte nach langer Ehe können denselben zweiten Rang haben. Bei kurzer Ehe greift ein unabhängiger Betreuungsgrund. Eine unaufgeklärte Dauerprüfung oder Betreuungslage gibt keinen dritten Rang vor."
    (familyCases.rules assessed ++ rivalRelatives.rules assessed ++ equalRank.rules assessed ++ insufficientFacts.rules assessed ++ durationNotExamined.rules assessed),
  demo "MANGELFALL-BERECHTIGUNG-UND-WIDERSTREIT" "Die Konkurrenzregel setzt gemeinsam ungedeckte Ansprüche mehrerer Personen gegenüber genau demselben Verpflichteten voraus. Gegenläufige Belege zu einer Person können eine andere positiv bestätigte Rangfolge unberührt lassen."
    (claimsCanBePaid.rules assessed ++ unrelatedDebtor.rules assessed ++ contradictoryChildRecord.rules assessed ++
      otherSureChild.rules assessed ++ contradictoryTarget.rules assessed)]

def package : Package := ⟨"post-divorce-ranking","Rang nachehelicher Unterhaltsansprüche im Mangelfall nach § 1582 BGB",cases⟩

end GermanLegalLean.BGB.PostDivorceRankingCases
