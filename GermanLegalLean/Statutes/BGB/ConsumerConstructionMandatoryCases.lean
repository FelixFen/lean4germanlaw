import GermanLegalLean.Statutes.BGB.ConsumerConstructionMandatory

namespace GermanLegalLean.BGB.ConsumerConstructionMandatoryCases

open ConsumerConstructionMandatory
open ConsumerBuildingDescription (ConsumerDeclaration)
open ConsumerConstructionWithdrawal (NotarialFile NotarialOccasion)
open PerformanceBreach (Occurrence)

def renovation : ConstructionContext := ⟨
  ⟨"Verbraucherbauvertrag K61","Jasmin","Bau GmbH Hof",100,.yes,.yes,.given .yes,.given .yes,.yes⟩,
  210,⟨"Altbau A6",.main .buildingOrStructure,.yes⟩,"Erhebliche Umgestaltung",.conversion .yes,.yes,.workOnly⟩
def construction : Setting := .construction renovation
def developer : Setting := .construction {renovation with landComponent := .heritableBuildingRight .yes}
def work : WorkContracts.Review := WorkContracts.Examples.contract
def privateRepair : Setting :=
  .consumerWork work
    ⟨work.ref.id,work.ref.customer,work.ref.contractor,(work.concluded.when?.bind AvoidanceGrounds.Moment.tick?).getD 0,
      .yes,.yes,.given .yes,.given .yes,.yes⟩
def event (name : String) (when : Tick) : Occurrence := ⟨name,when,.yes⟩

def legalDeclaration : ConsumerDeclaration := ⟨renovation.contract.id,renovation.contract.customer,
  event "Verbrauchererklärung E9" 99,.yes⟩
def notarial (o : NotarialOccasion) (b : Evidence) : NotarialFile :=
  ⟨renovation.contract.id,renovation.contract.business,renovation.contract.customer,o,b⟩
def completedNotarial (b : Evidence) : NotarialFile := notarial (.conclusion renovation.contract.atTime) b
def proposedNotarial (b : Evidence) : NotarialFile :=
  notarial (.proposedCourse legalDeclaration.made.name legalDeclaration.made.atTime) b

def documents (p : ConsumerConstructionDocuments.Phase) (forThirdParty : Bool := false) :
    ConsumerConstructionDocuments.Duty :=
  let d : ConsumerConstructionDocuments.Part :=
    ⟨renovation.contract.id,renovation.project.id,"Ausführung des Umbaus","Nachweis D5","Statikteil"⟩
  let reason : ConsumerConstructionDocuments.Reason :=
    if forThirdParty then
      .thirdParty ⟨d,p,"Kreditinstitut M5","Förderauflage F9",event "Anforderung A9" 107,
        event "Aussage über gegebene Förderung" 92,.yes,.yes,.yes⟩
    else .authority ⟨d,p,"Bauaufsicht","Vorschriften zur Standsicherheit",.yes⟩
  ⟨d,p,reason,.notCovered .yes,.yes,.found 149⟩

def reviewPosition (p : Provision) : PositionReview :=
  match p with
  | .descriptionDisclosure => .dutyToDescribe (.notByConsumerSide renovation.contract.id)
  | .withdrawalRight => .withdrawalAtConclusion (completedNotarial .no)
  | .withdrawalInstruction => .adviceBeforeDeclaration legalDeclaration (proposedNotarial .no)
  | .advanceDocumentation => .dutyToSupply (documents .preparation)
  | .finalDocumentation => .dutyToSupply (documents .completion)
  | .thirdPartyDocumentation => .dutyToSupply (documents .preparation true)
  | _ => .separatelyAssessed .yes

def clause (s : Setting) (p : Provision) (atTime : Tick := 100) : Clause :=
  ⟨s.contract.id,s.contract.customer,p,event "Klauselabrede K2" atTime,
    "Gesetzlicher Schutz der bezeichneten Norm","Die Abrede soll gerade diesen Schutz entfallen lassen",.yes,.yes,reviewPosition p⟩

def noWarning : Clause :=
  {clause privateRepair .acceptanceWarning privateRepair.contract.atTime with
    statutoryPosition := "Hinweis in Textform mit der Aufforderung zur Abnahme"
    contractPosition := "Schweigen führt auch ohne Hinweis zur Abnahme"}

def chosenDesign : Clause :=
  {clause construction .descriptionIncorporation with
    statutoryPosition := "Übernahme der Ausführungsangaben mit der gesetzlichen Ausnahme einer ausdrücklichen Abrede"
    contractPosition := "Ausdrücklich gemeinsam vereinbarte andere Ausführung"
    changesProtectedStatutoryEffect := .no}

def arrangement : Arrangement := ⟨renovation.contract.id,renovation.contract.customer,.advanceDocumentation,
  event "Formale Aufteilung Vertragsakten" 100,.formalSeparation,["Bauauftrag B1","Abwicklungsabrede B2"],.yes,.yes,
  .dutyToSupply (documents .preparation)⟩
def openIssue (g : Guard) : Bool := !(g.established || g.established false)

def expresslyLinked : List Provision := [
  .acceptanceWarning,.consumerConstruction,.constructionTextForm,.constructionChapter,.descriptionDisclosure,
  .descriptionIncorporation,.descriptionInterpretation,.bindingCompletionTerms,.withdrawalRight,
  .withdrawalInstruction,.advanceDocumentation,.finalDocumentation,.thirdPartyDocumentation]

set_option maxRecDepth 3072
set_option maxHeartbeats 10000000

theorem mandatory_effect_reaches_section_640_sentence_two_and_each_express_reference :
    (noWarning.barred privateRepair).established ∧
    (expresslyLinked.all fun p => ((clause construction p).barred construction).established) ∧
    ((clause construction (.unlisted "§ 640 Abs. 2 Satz 1")).barred construction).established false ∧
    ((clause construction (.unlisted "§ 650m")).barred construction).established false := by decide

theorem only_detrimental_deviations_are_barred_and_scope_exceptions_remain_effective :
    ((clause construction .constructionTextForm).barred construction).established ∧
    ({clause construction .constructionTextForm with worsensPositionOfThisConsumer := .no}.barred construction).established false ∧
    ({clause construction .constructionTextForm with agreed := event "Spätere Klausel" 220}.barred construction).established false ∧
    openIssue ({clause construction .bindingCompletionTerms with worsensPositionOfThisConsumer := .unknown}.barred construction) ∧
    (chosenDesign.barred construction).established false ∧
    ((clause developer .withdrawalRight).barred developer).established false ∧
    ((clause developer .descriptionIncorporation).barred developer).established false ∧
    ((clause developer .finalDocumentation).barred developer).established := by decide

theorem circumvention_requires_both_same_protected_transaction_and_deprivation_in_operation :
    (arrangement.protectionContinues construction).established ∧
    ({arrangement with stripsProtectedEffectInOperation := .no }.protectionContinues construction).established false ∧
    ({arrangement with plansTogetherConstituteThisProtectedTransaction := .no}.protectionContinues construction).established false ∧
    openIssue ({arrangement with plansTogetherConstituteThisProtectedTransaction := .disputed}.protectionContinues construction) ∧
    ({arrangement with kind := .noSeparateStructure}.protectionContinues construction).established false ∧
    ({arrangement with provision := .unlisted "§ 650m"}.protectionContinues construction).established false := by decide

theorem mandatory_effect_depends_on_underlying_duties_and_their_exceptions :
    let withdrawal := clause construction .withdrawalRight
    let informational := clause construction .withdrawalInstruction
    (withdrawal.barred construction).established ∧
    ({withdrawal with position := .withdrawalAtConclusion (completedNotarial .yes)}.barred construction).established false ∧
    openIssue ({withdrawal with position := .separatelyAssessed .yes}.barred construction) ∧
    (informational.barred construction).established ∧
    ({informational with position := .adviceBeforeDeclaration legalDeclaration (proposedNotarial .yes)}.barred
      construction).established false ∧
    openIssue ({informational with position := .adviceBeforeDeclaration legalDeclaration (completedNotarial .yes)}.barred
      construction) ∧
    let disclosure := clause construction .descriptionDisclosure
    ({disclosure with position := .dutyToDescribe (.byConsumer renovation.contract.id renovation.contract.customer .yes)}.barred
      construction).established false := by decide

private def wording (s : Setting) (id description : String) (a : Clause) : PackageCase :=
  {id,description,asOf := s.asOf,findings := [
    ⟨"scope-of-mandatory-rule",deviationSource :: a.provision.references,s.contract.id,
      "Die bezeichnete Materie gehört zur Schutzreichweite des § 650o.",a.provision.applicability s deviationSource,none⟩,
    ⟨"underlying-consumer-protection-applies",deviationSource :: a.provision.references,s.contract.id,
      "Die konkret betroffene Schutzposition trägt im bezeichneten Fall.",
      .all [a.provision.applicability s deviationSource,a.position.qualifies a.provision s deviationSource],none⟩,
    ⟨"detrimental-deviation-barred",deviationSource :: a.provision.references,s.contract.id,
      "Die bezeichnete Abrede kann die gesetzliche Wirkung für den Verbraucher nicht nachteilig ändern.",
      a.barred s,none⟩]}

private def disguised (id description : String) (a : Arrangement) : PackageCase :=
  {id,description,asOf := construction.asOf,findings := [
    ⟨"protected-rules-apply-despite-circumvention",circumventionSource :: a.provision.references,construction.contract.id,
      "Die bezeichnete Schutzvorschrift gilt auch bei der festgestellten anderweitigen Gestaltung.",
      a.protectionContinues construction,none⟩]}

def cases : List PackageCase := [
  wording privateRepair "650o-WERKVERTRAG-ABNAHMEHINWEIS" "Auch beim Verbrauchervertrag über eine Instrumentenrestaurierung soll der Abnahmehinweis entfallen."
    noWarning,
  wording construction "650o-TEXTFORM-ZUM-NACHTEIL" "Die Abrede soll die gesetzliche Textform zum Nachteil der Verbraucherin ausschließen."
    (clause construction .constructionTextForm),
  wording construction "650o-BAUBESCHREIBUNG-NACHTEIL" "Die verbraucherschützende Information aus § 650j soll vollständig entfallen."
    (clause construction .descriptionDisclosure),
  wording construction "650o-BAUBESCHREIBUNG-PLANUNGSAUSNAHME" "Die wesentlichen Planungsvorgaben der Verbraucherin lassen die Informationspflicht im konkreten Fall entfallen."
    {clause construction .descriptionDisclosure with
      position := .dutyToDescribe (.byConsumer renovation.contract.id renovation.contract.customer .yes)},
  wording construction "650o-BAUBESCHREIBUNG-ANDERS-VEREINBART" "Für die Leistung wird ausdrücklich eine andere Ausführung vereinbart. Die gesetzliche Regel selbst bleibt anwendbar."
    chosenDesign,
  wording construction "650o-FERTIGSTELLUNG-VERBESSERT" "Die abweichende Fertigstellungszusage verbessert die gesetzliche Rechtsposition."
    {clause construction .bindingCompletionTerms with worsensPositionOfThisConsumer := .no},
  wording construction "650o-WIDERRUF-AUSGESCHLOSSEN" "Die Abrede soll das im Prüffall sonst bestehende Widerrufsrecht ausschließen."
    (clause construction .withdrawalRight),
  wording construction "650o-WIDERRUF-NOTARIELLER-ABSCHLUSS" "Der abgeschlossene Vertrag ist notariell beurkundet. Die Klausel betrifft nur das gesetzliche Widerrufsrecht nach § 650l."
    {clause construction .withdrawalRight with position := .withdrawalAtConclusion (completedNotarial .yes)},
  wording construction "650o-WIDERRUFSBELEHRUNG-WIRKSAME-PFLICHT" "Zur maßgeblichen Verbrauchererklärung ist keine notarielle Abwicklung vorgesehen."
    (clause construction .withdrawalInstruction),
  wording construction "650o-WIDERRUFSBELEHRUNG-NOTARIELLER-KURS" "Für die bezeichnete Verbrauchererklärung ist der notarielle Vertragsschluss belegt."
    {clause construction .withdrawalInstruction with
      position := .adviceBeforeDeclaration legalDeclaration (proposedNotarial .yes)},
  wording developer "650o-WIDERRUF-BAUTRAEGER" "Die für das Bauträgergeschäft festgestellte Ausnahme betrifft die in Bezug genommene Widerrufsnorm."
    (clause developer .withdrawalRight),
  wording construction "650o-ABSCHLAGSREGEL-NICHT-VERWIESEN" "Die bezeichnete Regel des § 650m steht außerhalb des Verweisungskatalogs von § 650o."
    (clause construction (.unlisted "§ 650m")),
  wording construction "650o-NACHTEIL-OFFEN" "Ob die Abrede die Stellung der Verbraucherin gesetzlich verschlechtert, ist nicht festgestellt."
    {clause construction .finalDocumentation with worsensPositionOfThisConsumer := .unknown},
  disguised "650o-UMGEHUNG-DURCH-AUFSPALTUNG" "Zwei formal getrennte Akten bilden materiell denselben Verbrauchervertrag und unterlaufen seinen Unterlagenschutz."
    arrangement,
  disguised "650o-WIRKSAMER-SCHUTZ-TROTZ-AUFSPALTUNG" "Die unterschiedlichen Akten lassen den Schutz vor Ausführungsbeginn im Ergebnis voll bestehen."
    {arrangement with stripsProtectedEffectInOperation := .no},
  disguised "650o-MATERIELLE-EINHEIT-STREITIG" "Ob die getrennten Akten materiell das einheitliche geschützte Geschäft bilden, ist streitig."
    {arrangement with plansTogetherConstituteThisProtectedTransaction := .disputed}]

def package : Package := ⟨"consumer-construction-mandatory","Unabdingbarer Verbraucherschutz und Umgehung nach § 650o BGB",cases⟩

end GermanLegalLean.BGB.ConsumerConstructionMandatoryCases
