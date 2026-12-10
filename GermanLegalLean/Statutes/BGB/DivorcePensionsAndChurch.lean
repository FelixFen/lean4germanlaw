import GermanLegalLean.Statutes.BGB.DivorceRequirements

namespace GermanLegalLean.BGB.DivorcePensionsAndChurch

open FamilySupport
open MarriageImpediments (Key)
open KinshipAndParentage (Event)
open Std.Internal (Rat mkRat)

abbrev referenceSource := "bgb.1587.1.pension-equalization-subject-to-the-versausglg"
abbrev publicSource := "bgb.1587.1.statutory-and-other-public-old-age-rights"
abbrev privateSource := "bgb.1587.1.occupational-and-private-old-age-and-invalidity-rights"
abbrev internationalSource := "bgb.1587.1.domestic-and-foreign-rights-with-different-division-routes"
abbrev churchSource := "bgb.1588.1.civil-divorce-provisions-leave-ecclesiastical-marital-obligations-unaffected"

structure PensionKey where
  marriage : Key
  proceeding : String
  holder : String
  otherSpouse : String
  right : String
  deriving Repr, BEq

inductive PensionSystem where
  | statutoryPension | civilService | professional | occupational | privateOldAgeOrInvalidity | other
  deriving Repr, BEq

def PensionSystem.sources (s : PensionSystem) : List String :=
  match s with
  | .statutoryPension | .civilService | .professional => [referenceSource,publicSource]
  | .occupational | .privateOldAgeOrInvalidity => [referenceSource,privateSource]
  | .other => [referenceSource]

inductive Provider where
  | domestic (institution : String)
  | foreign (institution jurisdiction : String)
  | intergovernmental (institution : String)
  | supranational (institution : String)
  | unknown
  deriving Repr

def Provider.bound (p : Provider) : Guard :=
  let identified := match p with
    | .domestic name | .intergovernmental name | .supranational name => !name.isEmpty
    | .foreign name place => !name.isEmpty && !place.isEmpty
    | .unknown => false
  if identified then .top else gap internationalSource "Der maßgebliche Versorgungsträger und seine Zuordnung sind festgestellt"

def Provider.isOutsideDomesticInstitution (p : Provider) : Bool :=
  match p with
  | .foreign .. | .intergovernmental _ | .supranational _ => true
  | _ => false

inductive WaitingCondition where
  | waitingPeriod | minimumEmploymentPeriod | minimumInsuredPeriod | otherTemporalRequirement
  deriving Repr

inductive LegalStage where
  | payable (rightToOngoingPensionEstablished : Evidence)
  | expectation (legallyExistingRightInExpectation : Evidence)
  | temporalConditionOpen (condition : WaitingCondition) (expectationNonethelessLegallyAcquired : Evidence)
  | unknown
  deriving Repr

def LegalStage.qualifies (s : LegalStage) : Guard :=
  match s with
  | .payable e => fact referenceSource "Der Anspruch auf laufende Versorgung besteht rechtlich" e
  | .expectation e => fact referenceSource "Die konkrete Anwartschaft auf Versorgung besteht rechtlich" e
  | .temporalConditionOpen _ e =>
    fact referenceSource "Trotz unerfüllter Warte- oder Mindestzeit besteht nach § 2 Absatz 3 VersAusglG rechtlich eine Anwartschaft" e
  | .unknown => gap referenceSource "Anwartschaft oder laufender Versorgungsanspruch ist rechtlich konkret zugeordnet"

inductive PaymentForm where
  | pension
  | capitalOccupational
  | capitalCertifiedPrivate
  | capitalOther
  | unknown
  deriving Repr

def PaymentForm.allowed (f : PaymentForm) : Guard :=
  match f with
  | .pension | .capitalOccupational | .capitalCertifiedPrivate => .top
  | .capitalOther => .check "Eine allein auf Kapitalleistung gerichtete sonstige Position erfüllt diese Voraussetzungen nicht" false
  | .unknown => gap referenceSource "Leistungsform und gegebenenfalls ihre rechtliche Einordnung unter die gesetzliche Kapitalausnahme sind geklärt"

structure Right where
  key : PensionKey
  scheme : PensionSystem
  provider : Provider
  stage : LegalStage
  payment : PaymentForm
  createdOrMaintainedByWorkOrWealth : Evidence := .unknown
  legallySecuresOldAgeOrInvalidity : Evidence := .unknown
  deriving Repr

def Right.eligible (x : Right) : Guard := .all [x.stage.qualifies,x.payment.allowed,
  fact referenceSource "Das zugeordnete Recht wurde durch Arbeit oder Vermögen geschaffen oder aufrechterhalten"
    x.createdOrMaintainedByWorkOrWealth,
  fact referenceSource "Das zugeordnete Recht dient rechtlich der Absicherung im Alter oder bei Invalidität"
    x.legallySecuresOldAgeOrInvalidity]

structure PensionsContext where
  divorce : DivorceRequirements.Case
  petition : DivorceRequirements.Petition
  decision : DivorceRequirements.Decision
  deriving Repr

def Right.inDivorce (x : Right) (r : PensionsContext) : Guard :=
  if x.key.marriage != r.divorce.marriage || x.key.proceeding != r.divorce.proceeding then
    gap referenceSource "Versorgungsrecht, Ehe und Scheidung sind derselben Sache zugeordnet"
  else .all [r.decision.dissolves r.divorce r.petition,
    .check "Anrecht und seine Zuordnung zu genau einem der beiden Ehegatten sind bezeichnet"
      (!x.key.right.isEmpty && x.key.marriage.contains x.key.holder && x.key.marriage.contains x.key.otherSpouse &&
        x.key.holder != x.key.otherSpouse)]

structure PensionPeriod where
  key : PensionKey
  application : String
  petitionProperlyServed : Event
  marriagePeriodStarts : Tick
  marriagePeriodEnds : Tick
  datesLegallyCalculatedForThisMarriageAndService : Evidence := .unknown
  atMostThreeYearsAccordingToLaw : Evidence := .unknown
  thisRightHasABoundPortionAcquiredDuringThisMarriagePeriod : Evidence := .unknown
  serviceOccurredAfterFilingAndBeforeRulingWithinEqualTicks : Evidence := .unknown
  deriving Repr

def PensionPeriod.related (p : PensionPeriod) (x : Right) (r : PensionsContext) : Guard :=
  if p.key != x.key || p.application != r.petition.petition || p.application.isEmpty then
    gap referenceSource "Beginn, Ende, Zustellung und Ehezeitanteil gehören demselben Anrecht und Scheidungsantrag an"
  else .all [x.inDivorce r,
    p.petitionProperlyServed.byCutoff referenceSource "Der konkret verfahrensgebundene Scheidungsantrag ist rechtlich wirksam zugestellt"
      r.divorce.examinedAt,
    fact referenceSource "Die gesetzlichen Monatsgrenzen dieser Ehezeit wurden aus Eheschließung und Zustellung rechtlich bestimmt"
      (if p.datesLegallyCalculatedForThisMarriageAndService == .no then .unknown else p.datesLegallyCalculatedForThisMarriageAndService),
    (match p.petitionProperlyServed.time,r.petition.receivedAtCourt.time,r.decision.pronounced.time with
    | some service,some filing,some pronounced =>
      if p.datesLegallyCalculatedForThisMarriageAndService != .yes then .top
      else if p.marriagePeriodStarts ≤ r.divorce.marriageBegan && p.marriagePeriodStarts ≤ p.marriagePeriodEnds &&
        filing ≤ service && service ≤ pronounced && p.marriagePeriodEnds < service then
        if filing == service || service == pronounced then
          fact referenceSource "Die Zustellung folgte rechtlich auf Eingang und lag vor dem Ausspruch, auch innerhalb einer gemeinsamen Zeitmarke"
            p.serviceOccurredAfterFilingAndBeforeRulingWithinEqualTicks
        else .top
      else fact referenceSource "Die bestätigten Ehezeitgrenzen oder Zustellungsdaten widersprechen dem konkret festgestellten Verfahren"
        .disputed
    | _,_,_ => gap referenceSource "Gerichtseingang, Zustellung und Scheidungsausspruch sind zeitlich zugeordnet"),
    fact referenceSource "Ein Anteil dieses konkreten Versorgungsrechts wurde in genau der gesetzlichen Ehezeit erworben"
      p.thisRightHasABoundPortionAcquiredDuringThisMarriagePeriod]

structure RequestKey where
  marriage : Key
  proceeding : String
  deriving Repr, BEq

def PensionKey.requestKey (k : PensionKey) : RequestKey := ⟨k.marriage,k.proceeding⟩

structure Request where
  key : RequestKey
  record : String
  applicant : String
  request : Event
  effectiveForThisDivorceAndPensionEqualization : Evidence := .unknown
  deriving Repr

def Request.qualifies (q : Request) (x : Right) (r : PensionsContext) : Guard :=
  if q.key != x.key.requestKey || q.record.isEmpty || !x.key.marriage.contains q.applicant then
    gap referenceSource "Der Antrag bei kurzer Ehezeit stammt von einem Ehegatten im selben Verfahren"
  else .all [
    q.request.byCutoff referenceSource "Der Antrag auf Versorgungsausgleich wurde bis zur Prüfung rechtlich wirksam gestellt"
      r.divorce.examinedAt,
    (match q.request.time with
     | some date => .check "Der Antrag bezieht sich auf die seit der Eheschließung bestehende Ehezeit" (r.divorce.marriageBegan ≤ date)
     | none => gap referenceSource "Der Zeitpunkt des Antrags auf den Versorgungsausgleich ist bestimmt"),
    fact referenceSource "Der Antrag ist für den Ausgleich dieser Ehe bei kurzer Ehezeit rechtlich einschlägig"
      q.effectiveForThisDivorceAndPensionEqualization]

def Request.contradicts (a b : Request) : Bool :=
  let incompatible := fun x y : Evidence => (x == .yes && y == .no) || (x == .no && y == .yes)
  incompatible a.request.occurred b.request.occurred ||
  incompatible a.effectiveForThisDivorceAndPensionEqualization b.effectiveForThisDivorceAndPensionEqualization ||
  (a.request.occurred == .yes && b.request.occurred == .yes &&
    (match a.request.time,b.request.time with | some first,some second => first != second | _,_ => false))

structure RequestRecord where
  key : RequestKey
  requests : List Request
  allApplicableRequestsByEitherSpouseAreChecked : Evidence := .unknown
  deriving Repr

def RequestRecord.qualifies (q : RequestRecord) (x : Right) (r : PensionsContext) : Guard :=
  if q.key != x.key.requestKey then gap referenceSource "Die Antragsakte gehört zum Versorgungsausgleich dieser kurzen Ehe"
  else
    let scope := match q.allApplicableRequestsByEitherSpouseAreChecked with
      | .yes => .check "Anträge beider Ehegatten sind für diesen Versorgungsausgleich vollständig geprüft" false
      | .disputed => fact referenceSource "Vollständigkeit der Antragsakte beider Ehegatten ist streitig" .disputed
      | _ => gap referenceSource "Ein weiterer einschlägiger Antrag eines Ehegatten ist möglich"
    let relevant := q.requests.filter (fun a => a.key == x.key.requestKey)
    let references := (relevant.map (fun a => (a.record,a.applicant))).eraseDups
    .any (references.map (fun ref =>
      let group := relevant.filter (fun a => (a.record,a.applicant) == ref)
      if group.any (fun a => group.any (a.contradicts ·)) then
        fact referenceSource "Derselbe Antrag dieses Ehegatten enthält widersprechende Zeit- oder Wirksamkeitsaussagen" .disputed
      else .any (group.map (·.qualifies x r))) ++ [scope])

def PensionPeriod.qualifies (p : PensionPeriod) (x : Right) (r : PensionsContext) (q : RequestRecord) : Guard := .all [
  p.related x r,
  let short := fact referenceSource "Die konkret bestimmte Ehezeit beträgt höchstens drei Jahre" p.atMostThreeYearsAccordingToLaw
  .any [.deny short,q.qualifies x r]]

structure OrdinaryDivision where
  key : PensionKey
  anEffectiveAgreementDisplacesOrdinaryDivisionOfThisRight : Evidence := .unknown
  lackOfAdjustmentMaturityForOtherSection19Ground : Evidence := .unknown
  courtHasLegallyDeclinedDivisionOfThisRightUnderSection18 : Evidence := .unknown
  deriving Repr

def OrdinaryDivision.lackOfMaturity (a : OrdinaryDivision) (x : Right) : Guard :=
  let provenProvider := x.provider.bound
  let providerGround := if provenProvider.established then
    .check "Der zuständige Träger fällt unter die gesetzliche Gruppe ausländischer, zwischenstaatlicher oder überstaatlicher Träger"
      x.provider.isOutsideDomesticInstitution
    else provenProvider
  let otherGround := if a.key != x.key then
    gap internationalSource "Andere Reifehindernisse betreffen dasselbe Anrecht im konkreten Scheidungsverfahren"
  else fact internationalSource "Für dieses Anrecht ist ein anderer gesetzlicher Grund fehlender Ausgleichsreife belegt"
    a.lackOfAdjustmentMaturityForOtherSection19Ground
  .any [providerGround,otherGround]

def OrdinaryDivision.available (a : OrdinaryDivision) (x : Right) : Guard :=
  if a.key != x.key then gap referenceSource "Die konkrete Abweichung und Beurteilung bei Scheidung betreffen genau dieses Anrecht"
  else .all [.deny (a.lackOfMaturity x),
    .deny (fact referenceSource "Eine wirksame Vereinbarung verdrängt den gewöhnlichen Wertausgleich für genau dieses Anrecht"
      a.anEffectiveAgreementDisplacesOrdinaryDivisionOfThisRight),
    .deny (fact referenceSource "Für genau dieses Anrecht greift eine rechtlich festgestellte Ausnahme wegen Geringfügigkeit"
      a.courtHasLegallyDeclinedDivisionOfThisRightUnderSection18)]

structure MaritalPeriodKey where
  petition : String
  legalService : Tick
  calendarStart : Tick
  calendarEnd : Tick
  deriving Repr, BEq

def PensionPeriod.valuationKey (p : PensionPeriod) : Option MaritalPeriodKey :=
  p.petitionProperlyServed.time.map (fun date => ⟨p.application,date,p.marriagePeriodStarts,p.marriagePeriodEnds⟩)

structure MaritalValue where
  key : PensionKey
  period : MaritalPeriodKey
  quantity : Rat
  unit : String
  valuedLegallyForThisExactMaritalPortion : Evidence := .unknown
  deriving Repr

def MaritalValue.bound (v : MaritalValue) (x : Right) (p : PensionPeriod) : Guard :=
  if v.key != x.key || v.unit.isEmpty || p.valuationKey != some v.period then
    gap referenceSource "Versorgungswert und Bezugsgröße gehören zum bezeichneten Anrecht und genau der rechtlich bestimmten Ehezeit"
  else .all [
    .check "Der Ehezeitanteil ist als nicht negativer Wert in seiner eigenen Einheit angegeben" (0 ≤ v.quantity),
    fact referenceSource "Der Wert dieses konkreten Ehezeitanteils ist mit dem rechtlichen Bewertungsstichtag am Ende der Ehezeit festgestellt"
      v.valuedLegallyForThisExactMaritalPortion]

structure Assessment where
  right : Right
  period : PensionPeriod
  requests : RequestRecord
  ordinary : OrdinaryDivision
  value : Option MaritalValue
  deriving Repr

def Assessment.referred (a : Assessment) (r : PensionsContext) : Guard :=
  .all [a.right.eligible,a.period.qualifies a.right r a.requests]

def Assessment.regularlyAtDivorce (a : Assessment) (r : PensionsContext) : Guard :=
  .all [a.referred r,a.ordinary.available a.right]

def Assessment.deferred (a : Assessment) (r : PensionsContext) : Guard :=
  .all [a.referred r,a.ordinary.lackOfMaturity a.right]

def Assessment.regularHalf (a : Assessment) (r : PensionsContext) : Option Rat := do
  let amount ← a.value
  if (.all [a.regularlyAtDivorce r,amount.bound a.right a.period] : Guard).established then
    some (amount.quantity * mkRat 1 2)
  else none

def Assessment.rules (a : Assessment) (r : PensionsContext) : List (Branch String) :=
  let refs := a.right.scheme.sources
  let atTime := r.decision.legallyEffectiveFinality.time
  let subject := a.right.key.right
  let number := a.regularHalf r
  [emit "divorced-spouses-pension-right-within-versausglg" subject
    "Für dieses konkrete im In- oder Ausland bestehende Versorgungsanrecht richtet sich der Ausgleich nach dem Versorgungsausgleichsgesetz."
    refs (a.referred r) atTime,
   emit "pension-right-not-mature-for-value-equalization-at-divorce" subject
    "Für dieses Anrecht fehlt die Ausgleichsreife beim Wertausgleich der Scheidung. Ein späterer Ausgleich bedarf eigener Voraussetzungen."
    (refs ++ [internationalSource]) (a.deferred r) atTime,
   emit "ordinary-pension-value-equalization-at-divorce" subject
    "Das begründete Anrecht ist im geprüften gewöhnlichen Wertausgleich bei der Scheidung zu berücksichtigen."
    refs (a.regularlyAtDivorce r) atTime,
   emit "pension-one-half-of-the-bound-marital-accrual" subject
    (match a.value,number with
     | some measured,some quantity => s!"Die Hälfte des bewerteten Ehezeitanteils beträgt {quantity} {measured.unit}."
     | _,_ => "Die Hälfte des konkret rechtlich bewerteten Ehezeitanteils wird im Regelzweig nach dem VersAusglG bestimmt.")
    refs (.all [a.regularlyAtDivorce r,
      match a.value with | some v => v.bound a.right a.period | none => gap referenceSource "Der Ehezeitanteil ist in seiner Einheit bewertet"])
    atTime]

inductive CivilDivorceIssue where
  | divorceRequirements | homeAndHousehold | spousalMaintenance | pensionEqualization
  | outsideThisSection | unknown
  deriving Repr

structure EcclesiasticalDuty where
  marriage : Key
  civilMeasure : String
  civilIssue : CivilDivorceIssue
  civilLegalAssessmentAt : Tick
  churchCommunity : String
  identifiedObligation : String
  religiousMarriageRelatedObligationLegallyIdentified : Evidence := .unknown
  obligationExistsForThisMarriageUnderEcclesiasticalRules : Evidence := .unknown
  deriving Repr

def EcclesiasticalDuty.unaffectedBy (a : EcclesiasticalDuty) (r : DivorceRequirements.Case) : Guard :=
  if a.marriage != r.marriage || a.civilMeasure.isEmpty || a.churchCommunity.isEmpty || a.identifiedObligation.isEmpty then
    gap churchSource "Zivile Maßnahme und behauptete kirchliche Ehepflicht sind für die konkret bezeichnete Ehe zugeordnet"
  else .all [r.bound churchSource,
    .check "Die zivile Beurteilung liegt zeitlich in derselben geprüften Ehesache"
      (r.marriageBegan ≤ a.civilLegalAssessmentAt && a.civilLegalAssessmentAt ≤ r.examinedAt),
    (match a.civilIssue with
     | .outsideThisSection => .check "Die bezeichnete zivile Frage liegt außerhalb des von § 1588 erfassten Scheidungsabschnitts" false
     | .unknown => gap churchSource "Die konkrete zivilrechtliche Maßnahme wird einer Vorschrift des Scheidungsabschnitts zugeordnet"
     | _ => .top),
    fact churchSource "Die konkret bezeichnete Verpflichtung ist ihrem rechtlich bewerteten Gegenstand nach eine kirchliche Verpflichtung in Ansehung der Ehe"
      a.religiousMarriageRelatedObligationLegallyIdentified,
    fact churchSource "Die bezeichnete Ehepflicht besteht nach den eigenständig geprüften kirchlichen Regeln bei der betroffenen Ehe"
      a.obligationExistsForThisMarriageUnderEcclesiasticalRules]

def EcclesiasticalDuty.rule (a : EcclesiasticalDuty) (r : DivorceRequirements.Case) : Branch String :=
  emit "civil-divorce-section-leaves-the-identified-ecclesiastical-duty-unaffected" a.identifiedObligation
    "Die bezeichnete Vorschrift des zivilrechtlichen Scheidungsabschnitts berührt diese kirchliche Verpflichtung in Ansehung der Ehe nicht."
    [churchSource] (a.unaffectedBy r) (some a.civilLegalAssessmentAt)

end GermanLegalLean.BGB.DivorcePensionsAndChurch
