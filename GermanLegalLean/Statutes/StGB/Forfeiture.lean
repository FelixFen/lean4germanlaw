import GermanLegalLean.Statutes.StGB.Package

namespace GermanLegalLean.StGB.Forfeiture

open GermanLegalLean.BGB

/-- Aussagenkennungen der Quellenakte `stgb-forfeiture`. -/
def proceeds73Source := "stgb.73.1.forfeiture-of-obtained-by-offender-or-participant"
def benefits73Source := "stgb.73.2.forfeiture-of-benefits-drawn"
def substituteSale73Source := "stgb.73.3.nr1.substitute-acquired-by-sale-or-replacement"
def substituteRight73Source := "stgb.73.3.nr2.substitute-acquired-by-obtained-right"
def extended73aSource := "stgb.73a.1.extended-forfeiture-other-unlawful-acts"
def priorOrder73aSource := "stgb.73a.2.prior-extended-order-taken-into-account"
def otherNr1Source := "stgb.73b.1.nr1.other-obtained-offender-acted-for-him"
def otherNr2aSource := "stgb.73b.1.nr2.other-transferred-gratuitously-or-with-recognition"
def otherNr2bSource := "stgb.73b.1.nr2.other-transferred-gratuitously-or-with-recognition"
def otherNr3aSource := "stgb.73b.1.nr3.other-inherited-or-compulsory-share-or-legacy"
def otherNr3bSource := "stgb.73b.1.nr3.other-inherited-or-compulsory-share-or-legacy"
def otherBarrierSource := "stgb.73b.1.sentence2.nr2-nr3-barred-after-innocent-paid-transfer"
def otherEquivalentSource := "stgb.73b.2.other-equivalent-object-or-benefits"
def otherAcquiredSaleSource := "stgb.73b.3.nr1.other-acquired-by-sale-or-replacement"
def otherAcquiredRightSource := "stgb.73b.3.nr2.other-acquired-by-obtained-right"
def valueProceeds73cSource := "stgb.73c.1.value-of-obtained-if-forfeiture-impossible-or-substitute-waived"
def valueProceedsBeside73cSource := "stgb.73c.2.value-beside-object-if-object-value-falls-short"
def tatProduct74Source := "stgb.74.1.tatproducts-from-intentional-act"
def tatMeans74Source := "stgb.74.1.tatmeans-used-or-intended"
def tatObject74Source := "stgb.74.2.tatobjects-under-special-provisions"
def belonging74Source := "stgb.74.3.belonging-to-offender-at-decision"
def lawRefers74aSource := "stgb.74a.1.law-refers-to-forfeiture-despite-third-party-ownership"
def lightContribution74aSource := "stgb.74a.1.nr1.owner-lightly-contributed-to-means-or-object"
def reprehensibleAcquisition74aSource := "stgb.74a.1.nr2.owner-reprehensibly-acquired-with-knowledge"
def security74bSource := "stgb.74b.1.security-forfeiture-danger"
def noFault74bSource := "stgb.74b.1.nr1.offender-acted-without-fault"
def belongsOther74bSource := "stgb.74b.1.nr2.object-belongs-to-other"
def compOther74bSource := "stgb.74b.2.other-compensated-considering-market-value"
def compBurdened74bSource := "stgb.74b.2.sentence2.burdened-right-holder-compensated"
def exclLight74bSource := "stgb.74b.3.nr1a.light-contribution-excludes-compensation"
def exclReprehensible74bSource := "stgb.74b.3.nr1b.reprehensible-acquisition-excludes-compensation"
def exclNonCriminal74bSource := "stgb.74b.3.nr2.non-criminal-withdrawal-excludes-compensation"
def hardship74bSource := "stgb.74b.3.sentence2.compensation-despite-exclusion-unfair-hardship"
def valueObject74cSource := "stgb.74c.1.value-of-object-if-forfeiture-frustrated"
def valueBeside74cSource := "stgb.74c.2.sentence1.value-beside-or-instead-of-burdened-object"
def valueBeside74cSentence2Source := "stgb.74c.2.sentence2.value-beside-measured-by-burden"
def estimation74cSource := "stgb.74c.3.value-and-burden-may-be-estimated"
def copies74dSource := "stgb.74d.1.embodiments-of-content-forfeited"
def devices74dSource := "stgb.74d.1.sentence2.devices-made-unusable"
def scope74dSource := "stgb.74d.2.scope-of-copies-forfeiture"
def copiesExtended74dSource := "stgb.74d.3.sentence1.extended-forfeiture-only-with-further-circumstances"
def possession74dAbs3Nr1Source := "stgb.74d.3.nr1.possession-or-intended-by-listed-persons"
def prevention74dAbs3Nr2Source := "stgb.74d.3.nr2.measures-necessary-to-prevent-unlawful-spread"
def publicAccess74dSource := "stgb.74d.4.public-access-equated-with-distribution"
def comp74dSource := "stgb.74d.5.sentence1.other-owner-or-right-holder-compensated"
def comp74dSentence2Source := "stgb.74d.5.sentence2.section-74b-3-applies-correspondingly"
def attribution74eSource := "stgb.74e.1.leader-act-attributed-to-represented"
def disprop74fSource := "stgb.74f.1.sentence1.disproportionate-forfeiture-prohibited"
def reservation74fSource := "stgb.74f.1.sentence2.forfeiture-reserved-less-severe-measure"
def instruction74fSource := "stgb.74f.1.sentence3.less-severe-instructions-considered"
def compliance74fSource := "stgb.74f.1.sentence4.reservation-lifted-or-subsequent-forfeiture"
def limitation74fSource := "stgb.74f.1.sentence5.forfeiture-limited-to-part"
def unusable74fSource := "stgb.74f.2.reservation-correspondingly-for-unusable-making"

structure Facts where
  actSubject : String := "Einziehungsgegenstand S"
  actAt : Tick := 10
  decisionAt : Tick := 20
  legallyFinalAt : Tick := 20
  asOf : Tick := 20
  offenderOrParticipant : Evidence := .unknown
  obtainedThroughOrForAct : Evidence := .unknown
  drawnBenefitsFromObtained : Evidence := .unknown
  acquiredBySaleOrReplacement : Evidence := .unknown
  acquiredByObtainedRight : Evidence := .unknown
  unlawfulActCommitted73a : Evidence := .unknown
  objectObtainedByOtherUnlawfulActs : Evidence := .unknown
  participatedInOtherActBeforeOrder : Evidence := .unknown
  renewedForfeitureDecision : Evidence := .unknown
  priorExtendedOrderConsidered : Evidence := .unknown
  otherIsNotOffenderOrParticipant : Evidence := .unknown
  otherObtainedOffenderActedForHim : Evidence := .unknown
  transferredGratuitouslyOrWithoutLegalGround73b : Evidence := .unknown
  transferredWithRecognition73b : Evidence := .unknown
  inheritedByOther73b : Evidence := .unknown
  compulsoryShareOrLegacy73b : Evidence := .unknown
  priorInnocentPaidTransfer73b : Evidence := .unknown
  otherObtainedEquivalentObject73b : Evidence := .unknown
  otherDrewBenefits73b : Evidence := .unknown
  otherAcquiredBySaleOrReplacement73b : Evidence := .unknown
  otherAcquiredByObtainedRight73b : Evidence := .unknown
  forfeitureOfObtainedImpossible73c : Evidence := .unknown
  substituteForfeitureWaived73c : Evidence := .unknown
  objectValueFallsShort73c : Evidence := .unknown
  intentionalAct74 : Evidence := .unknown
  producedByIntentionalAct74 : Evidence := .unknown
  usedOrIntendedForCommissionOrPreparation74 : Evidence := .unknown
  actRefersToObject74 : Evidence := .unknown
  specialProvisionForTatobjekt74 : Evidence := .unknown
  belongsToOffenderOrParticipantAtDecision74 : Evidence := .unknown
  lawRefersTo74a : Evidence := .unknown
  objectBelongsToContributorAtDecision74a : Evidence := .unknown
  lightlyContributedToMeansOrObject : Evidence := .unknown
  reprehensiblyAcquiredWithKnowledge : Evidence := .unknown
  dangerToPublicOrUnlawfulUse74b : Evidence := .unknown
  offenderActedWithoutFault74b : Evidence := .unknown
  objectBelongsToOther74b : Evidence := .unknown
  burdenedRightExtinguishedOrImpaired74b : Evidence := .unknown
  compensationConsideringMarketValue74b : Evidence := .unknown
  nonCriminalWithdrawalWithoutCompensationLawful74b : Evidence := .unknown
  unfairHardship74b : Evidence := .unknown
  forfeitureImpossible74c : Evidence := .unknown
  burdenedWithThirdPartyRightBeforeDecision74c : Evidence := .unknown
  thirdPartyRightExtinctionBarred74c : Evidence := .unknown
  valueCanBeEstimated74c : Evidence := .unknown
  contentDistributionWouldRealizeOffence74d : Evidence := .unknown
  contentSpreadOrIntendedByUnlawfulAct74d : Evidence := .unknown
  inScopePossession74dAbs2 : Evidence := .unknown
  devicesUsedOrTemplate74d : Evidence := .unknown
  contentOnlyWithFurtherCircumstances74dAbs3 : Evidence := .unknown
  inPossessionOrIntendedByListedPersons74dAbs3Nr1 : Evidence := .unknown
  preventionNecessary74dAbs3Nr2 : Evidence := .unknown
  madePubliclyAccessible74dAbs4 : Evidence := .unknown
  otherOwnershipAtFinalityOrBurdenedRight74dAbs5 : Evidence := .unknown
  compensation74dConsideringMarketValue : Evidence := .unknown
  listedLeadingRole74e : Evidence := .unknown
  actWouldPermitForfeitureOrExcludeCompensation74e : Evidence := .unknown
  forfeitureNotPrescribed74f : Evidence := .unknown
  disproportionate74f : Evidence := .unknown
  case74Or74a74f : Evidence := .unknown
  case74To74bOr74d74f : Evidence := .unknown
  lessSevereMeasureSuffices74f : Evidence := .unknown
  instructionMakeUnusable74fNr1 : Evidence := .unknown
  instructionRemoveFacilitiesOrAlter74fNr2 : Evidence := .unknown
  instructionDisposeSpecifiedWay74fNr3 : Evidence := .unknown
  instructionFollowed74f : Evidence := .unknown
  instructionNotFollowed74f : Evidence := .unknown
  limitationToPartPossible74f : Evidence := .unknown
  /-- Wert des Erlangten in Eurocent (§ 73c); `none` hält den Betrag offen. -/
  obtainedValueCents : Option Nat := none
  /-- Angeordneter Geldbetrag in Eurocent (§§ 73c, 74c). -/
  valueAmountCents : Option Nat := none
  /-- Wert des Gegenstandes in Eurocent: verbliebener Gegenstandswert (§ 73c Abs. 2),
      Wert des § 73b Abs. 2 entsprechenden Gegenstandes oder Gegenstandswert (§ 74c). -/
  objectValueCents : Option Nat := none
  /-- Wert der Belastung in Eurocent (§ 74c Abs. 2). -/
  burdenValueCents : Option Nat := none
  deriving Repr

inductive Outcome where
  | proceedsForfeiture
  | benefitsForfeiture
  | substituteSaleReplacement
  | substituteObtainedRight
  | extendedForfeiture
  | priorOrderConsidered
  | otherActedForHim
  | otherTransferredNr2
  | otherTransferredNr3
  | otherEquivalentOrBenefits
  | otherSubstituteAcquired
  | valueProceeds73c
  | valueProceedsBeside73c
  | tatProductForfeiture
  | tatMeansForfeiture
  | tatObjectSpecial
  | forfeiture74a
  | securityForfeiture
  | compensationOther74b
  | compensationBurdened74b
  | noCompensation74b
  | compensationHardship74b
  | valueObject74c
  | valueBurdenBeside74c
  | valueEstimation74c
  | copiesForfeiture74d
  | devicesUnusable74d
  | copiesExtended74d
  | publicAccessEquated74d
  | compensation74d
  | organAttribution74e
  | disproportionateProhibited74f
  | reservationLessSevere74f
  | reservationLifted74f
  | subsequentForfeiture74f
  | limitationToPart74f
  | unusableReservation74f
  deriving Repr

def Outcome.text : Outcome → String
  | .proceedsForfeiture =>
      "Der Täter oder Teilnehmer hat durch eine rechtswidrige Tat oder für sie etwas erlangt; das Gericht ordnet dessen Einziehung an (§ 73 Abs. 1)."
  | .benefitsForfeiture =>
      "Der Täter oder Teilnehmer hat Nutzungen aus dem Erlangten gezogen; das Gericht ordnet auch deren Einziehung an (§ 73 Abs. 2)."
  | .substituteSaleReplacement =>
      "Das Gericht kann die Einziehung der Gegenstände anordnen, die der Täter oder Teilnehmer durch Veräußerung des Erlangten oder als Ersatz für dessen Zerstörung, Beschädigung oder Entziehung erworben hat (§ 73 Abs. 3 Nr. 1)."
  | .substituteObtainedRight =>
      "Das Gericht kann die Einziehung der Gegenstände anordnen, die der Täter oder Teilnehmer auf Grund eines erlangten Rechts erworben hat (§ 73 Abs. 3 Nr. 2)."
  | .extendedForfeiture =>
      "Ist eine rechtswidrige Tat begangen worden, ordnet das Gericht die Einziehung von Gegenständen des Täters oder Teilnehmers auch dann an, wenn diese durch andere rechtswidrige Taten oder für sie erlangt worden sind (§ 73a Abs. 1)."
  | .priorOrderConsidered =>
      "Bei erneuter Entscheidung über die Einziehung nach § 73a Abs. 1 berücksichtigt das Gericht die bereits ergangene Anordnung (§ 73a Abs. 2)."
  | .otherActedForHim =>
      "Die Einziehung nach § 73 richtet sich gegen einen anderen, der durch die Tat etwas erlangt hat und für den der Täter oder Teilnehmer gehandelt hat (§ 73b Abs. 1 Satz 1 Nr. 1)."
  | .otherTransferredNr2 =>
      "Die Einziehung richtet sich gegen einen anderen, dem das Erlangte unentgeltlich oder ohne rechtlichen Grund übertragen wurde oder der bei der Übertragung erkannt hat oder hätte erkennen müssen, dass es aus einer rechtswidrigen Tat herrührt (§ 73b Abs. 1 Satz 1 Nr. 2)."
  | .otherTransferredNr3 =>
      "Die Einziehung richtet sich gegen einen anderen, auf den das Erlangte als Erbe übergegangen ist oder als Pflichtteilsberechtigter oder Vermächtnisnehmer übertragen worden ist (§ 73b Abs. 1 Satz 1 Nr. 3)."
  | .otherEquivalentOrBenefits =>
      "Erlangt der andere unter den Voraussetzungen des § 73b Abs. 1 Satz 1 Nr. 2 oder Nr. 3 einen Gegenstand, der dem Wert des Erlangten entspricht, oder gezogene Nutzungen, ordnet das Gericht auch deren Einziehung an (§ 73b Abs. 2)."
  | .otherSubstituteAcquired =>
      "Unter den Voraussetzungen des § 73b Abs. 1 Satz 1 Nr. 2 oder Nr. 3 kann das Gericht auch die Einziehung dessen anordnen, was durch Veräußerung des erlangten Gegenstandes, als Ersatz oder auf Grund eines erlangten Rechts erworben wurde (§ 73b Abs. 3)."
  | .valueProceeds73c =>
      "Ist die Einziehung des Erlangten nicht möglich oder wird von der Einziehung eines Ersatzgegenstandes abgesehen, ordnet das Gericht die Einziehung eines Geldbetrages an, der dem Wert des Erlangten entspricht (§ 73c Satz 1)."
  | .valueProceedsBeside73c =>
      "Neben der Einziehung eines Gegenstandes ordnet das Gericht die Einziehung eines Geldbetrages an, soweit dessen Wert hinter dem Wert des zunächst Erlangten zurückbleibt (§ 73c Satz 2)."
  | .tatProductForfeiture =>
      "Gegenstände, die durch eine vorsätzliche Tat hervorgebracht worden sind (Tatprodukte), können eingezogen werden, wenn sie zur Zeit der Entscheidung dem Täter oder Teilnehmer gehören oder zustehen (§ 74 Abs. 1 und 3)."
  | .tatMeansForfeiture =>
      "Gegenstände, die zu Begehung oder Vorbereitung einer vorsätzlichen Tat gebraucht worden oder bestimmt gewesen sind (Tatmittel), können eingezogen werden, wenn sie zur Zeit der Entscheidung dem Täter oder Teilnehmer gehören oder zustehen (§ 74 Abs. 1 und 3)."
  | .tatObjectSpecial =>
      "Gegenstände, auf die sich eine Straftat bezieht (Tatobjekte), unterliegen der Einziehung nach der Maßgabe besonderer Vorschriften; die Zugehörigkeit zum Täter oder Teilnehmer zur Zeit der Entscheidung bleibt Voraussetzung (§ 74 Abs. 2 und 3)."
  | .forfeiture74a =>
      "Verweist ein Gesetz auf § 74a, können Gegenstände abweichend von § 74 Abs. 3 eingezogen werden, wenn der Eigentümer mindestens leichtfertig beigetragen hat oder den Gegenstand in Kenntnis in verwerflicher Weise erworben hat (§ 74a)."
  | .securityForfeiture =>
      "Gefährden Gegenstände die Allgemeinheit oder besteht die Gefahr, dass sie rechtswidrigen Taten dienen werden, können sie eingezogen werden, wenn der Täter ohne Schuld handelte oder sie einem anderen gehören oder zustehen (§ 74b Abs. 1)."
  | .compensationOther74b =>
      "Der andere wird in den Fällen des § 74b Abs. 1 Nr. 2 aus der Staatskasse unter Berücksichtigung des Verkehrswertes angemessen in Geld entschädigt (§ 74b Abs. 2 Satz 1)."
  | .compensationBurdened74b =>
      "Ist der eingezogene Gegenstand mit dem Recht eines anderen belastet, das durch die Entscheidung erloschen oder beeinträchtigt ist, wird dieser ebenso entschädigt (§ 74b Abs. 2 Satz 2)."
  | .noCompensation74b =>
      "Eine Entschädigung wird nicht gewährt, wenn der Berechtigte leichtfertig beigetragen oder in Kenntnis verwerflich erworben hat oder ihm der Gegenstand außerhalb des Strafrechts ohne Entschädigung dauerhaft entzogen werden könnte (§ 74b Abs. 3 Satz 1)."
  | .compensationHardship74b =>
      "Abweichend von § 74b Abs. 3 Satz 1 kann eine Entschädigung gewährt werden, wenn es eine unbillige Härte wäre, sie zu versagen (§ 74b Abs. 3 Satz 2)."
  | .valueObject74c =>
      "Ist die Einziehung eines Gegenstandes nicht möglich, weil der Täter oder Teilnehmer ihn veräußert, verbraucht oder die Einziehung vereitelt hat, kann das Gericht die Einziehung eines Geldbetrages anordnen, der dem Wert des Gegenstandes entspricht (§ 74c Abs. 1)."
  | .valueBurdenBeside74c =>
      "Wird der Gegenstand vor der Entscheidung mit dem Recht eines Dritten belastet, dessen Erlöschen nicht oder ohne Entschädigung nicht angeordnet werden kann, kann Wertersatz neben der Einziehung nach dem Wert der Belastung angeordnet werden (§ 74c Abs. 2)."
  | .valueEstimation74c =>
      "Der Wert des Gegenstandes und der Belastung kann geschätzt werden (§ 74c Abs. 3)."
  | .copiesForfeiture74d =>
      "Verkörperungen eines Inhalts, dessen vorsätzliche Verbreitung den Tatbestand eines Strafgesetzes verwirklichen würde, werden eingezogen, wenn der Inhalt durch eine rechtswidrige Tat verbreitet oder zur Verbreitung bestimmt worden ist (§ 74d Abs. 1 Satz 1)."
  | .devicesUnusable74d =>
      "Zugleich wird angeordnet, dass die zur Herstellung der Verkörperungen gebrauchten oder bestimmten Vorrichtungen unbrauchbar gemacht werden (§ 74d Abs. 1 Satz 2)."
  | .copiesExtended74d =>
      "Bei einem Inhalt, dessen vorsätzliche Verbreitung nur mit weiteren Tatumständen den Tatbestand verwirklichen würde, werden Verkörperungen und Vorrichtungen nur eingezogen beziehungsweise unbrauchbar gemacht, soweit sie sich im Besitz der bezeichneten Personen befinden oder von ihnen zur Verbreitung bestimmt sind und die Maßnahmen zur Verhinderung gesetzwidrigen Verbreitens erforderlich sind (§ 74d Abs. 3)."
  | .publicAccessEquated74d =>
      "Dem Verbreiten im Sinne des § 74d steht es gleich, wenn ein Inhalt der Öffentlichkeit zugänglich gemacht wird (§ 74d Abs. 4)."
  | .compensation74d =>
      "Stand das Eigentum zur Zeit der Rechtskraft einem anderen zu oder war der Gegenstand mit einem erloschenen oder beeinträchtigten Recht eines Dritten belastet, wird dieser aus der Staatskasse unter Berücksichtigung des Verkehrswertes entschädigt; § 74b Abs. 3 gilt entsprechend (§ 74d Abs. 5)."
  | .organAttribution74e =>
      "Die Handlung einer in § 74e Nr. 1 bis 5 bezeichneten Person wird bei Anwendung der §§ 74 bis 74c dem Vertretenen zugerechnet, wenn sie ihm gegenüber die Einziehung oder den Ausschluss der Entschädigung zulassen würde (§ 74e)."
  | .disproportionateProhibited74f =>
      "Ist die Einziehung nicht vorgeschrieben, darf sie in den Fällen der §§ 74 und 74a nicht angeordnet werden, wenn sie zur begangenen Tat und zum Vorwurf außer Verhältnis stünde (§ 74f Abs. 1 Satz 1)."
  | .reservationLessSevere74f =>
      "In den Fällen der §§ 74 bis 74b und 74d ordnet das Gericht an, dass die Einziehung vorbehalten bleibt, wenn ihr Zweck auch durch eine weniger einschneidende Maßnahme erreicht werden kann (§ 74f Abs. 1 Satz 2)."
  | .reservationLifted74f =>
      "Wird die Anweisung einer weniger einschneidenden Maßnahme befolgt, wird der Vorbehalt der Einziehung aufgehoben (§ 74f Abs. 1 Satz 4, erste Alternative)."
  | .subsequentForfeiture74f =>
      "Wird die Anweisung nicht befolgt, ordnet das Gericht die Einziehung nachträglich an (§ 74f Abs. 1 Satz 4, zweite Alternative)."
  | .limitationToPart74f =>
      "Ist die Einziehung nicht vorgeschrieben, kann sie auf einen Teil der Gegenstände beschränkt werden (§ 74f Abs. 1 Satz 5)."
  | .unusableReservation74f =>
      "Bei der Unbrauchbarmachung nach § 74d gilt § 74f Abs. 1 Satz 2 und 3 entsprechend: Der Vorbehalt einer weniger einschneidenden Maßnahme kommt auch für die Unbrauchbarmachung in Betracht (§ 74f Abs. 2)."

/-- Entscheidungszeit-Guard: Die Entscheidung liegt spätestens zum Bezugspunkt. -/
def decisionGuard (facts : Facts) : Guard :=
  observedTime "Entscheidung" facts.decisionAt facts.asOf

/-- Betrags-Gleichheit: nur bei zwei festgestellten Beträgen als `.check`,
    sonst als offener Fremdbeleg. `amount == target` in Eurocent. -/
def amountEqualsGuard (label : String) (target amount : Option Nat) (sources : List String) : Guard :=
  match target, amount with
  | some t, some a => .check label (decide (a = t))
  | _, _ => .fact label .unknown sources

/-- Fehlbetrag-Gleichheit des § 73c Satz 2: Geldbetrag plus verbliebener
    Gegenstandswert entspricht dem Wert des zunächst Erlangten. -/
def shortfallGuard (label : String) (obtained object amount : Option Nat) (sources : List String) : Guard :=
  match obtained, object, amount with
  | some o, some obj, some a => .check label (decide (a + obj = o))
  | _, _, _ => .fact label .unknown sources

/-- § 73b Abs. 1 Satz 1 Nr. 2: unentgeltliche Übertragung oder Übertragung mit Erkennen. -/
def nr2Guard (facts : Facts) : Guard :=
  .any [.fact "Dem anderen wurde das Erlangte unentgeltlich oder ohne rechtlichen Grund übertragen"
      facts.transferredGratuitouslyOrWithoutLegalGround73b [otherNr2aSource],
    .fact "Dem anderen wurde das Erlangte übertragen und er hat erkannt oder hätte erkennen müssen, dass es aus einer rechtswidrigen Tat herrührt"
      facts.transferredWithRecognition73b [otherNr2bSource]]

/-- § 73b Abs. 1 Satz 1 Nr. 3: Übergang als Erbe oder Übertragung als Pflichtteilsberechtigter/Vermächtnisnehmer. -/
def nr3Guard (facts : Facts) : Guard :=
  .any [.fact "Das Erlangte ist auf den anderen als Erbe übergegangen"
      facts.inheritedByOther73b [otherNr3aSource],
    .fact "Das Erlangte wurde dem anderen als Pflichtteilsberechtigtem oder Vermächtnisnehmer übertragen"
      facts.compulsoryShareOrLegacy73b [otherNr3bSource]]

/-- § 73b Abs. 1 Satz 2: Schranke entgeltlicher, grundhafter Übertragung an einen
    Dritten ohne Erkennenmüssen. Nur ausdrücklicher Gegenbeleg sperrt Nr. 2 und 3. -/
def noBarrierGuard (facts : Facts) : Guard :=
  .deny (.fact "Das Erlangte wurde zuvor einem Dritten, der nicht erkannt hat oder hätte erkennen müssen, entgeltlich und mit rechtlichem Grund übertragen"
    facts.priorInnocentPaidTransfer73b [otherBarrierSource])

/-- § 74f Abs. 1 Satz 3: Anweisungsalternativen (unbrauchbar machen, Einrichtungen
    beseitigen oder ändern, in bestimmter Weise verfügen). -/
def instructionAnyGuard (facts : Facts) : Guard :=
  .any [.fact "Die Anweisung, die Gegenstände unbrauchbar zu machen, kommt in Betracht"
      facts.instructionMakeUnusable74fNr1 [instruction74fSource],
    .fact "Die Anweisung, bestimmte Einrichtungen oder Kennzeichen zu beseitigen oder die Gegenstände sonst zu ändern, kommt in Betracht"
      facts.instructionRemoveFacilitiesOrAlter74fNr2 [instruction74fSource],
    .fact "Die Anweisung, über die Gegenstände in bestimmter Weise zu verfügen, kommt in Betracht"
      facts.instructionDisposeSpecifiedWay74fNr3 [instruction74fSource]]

/-- § 74b Abs. 3 Satz 1 und § 74a Nr. 1, 2: Entschädigungsausschluss-Umstände. -/
def exclusionAnyGuard (facts : Facts) : Guard :=
  .any [.fact "Der Berechtigte hat mindestens leichtfertig dazu beigetragen, dass der Gegenstand als Tatmittel verwendet worden oder Tatobjekt gewesen ist"
      facts.lightlyContributedToMeansOrObject [exclLight74bSource],
    .fact "Der Berechtigte hat den Gegenstand oder das Recht in Kenntnis der einziehungsbegründenden Umstände in verwerflicher Weise erworben"
      facts.reprehensiblyAcquiredWithKnowledge [exclReprehensible74bSource],
    .fact "Es wäre zulässig, dem Berechtigten den Gegenstand oder das Recht außerhalb des Strafrechts ohne Entschädigung dauerhaft zu entziehen"
      facts.nonCriminalWithdrawalWithoutCompensationLawful74b [exclNonCriminal74bSource]]

def proceedsRule (facts : Facts) : Branch Outcome :=
  ⟨"forfeiture-of-proceeds-73-1", [proceeds73Source], facts.actSubject, .proceedsForfeiture,
    .all [decisionGuard facts,
      .fact "Der Betroffene ist Täter oder Teilnehmer" facts.offenderOrParticipant [proceeds73Source],
      .fact "Der Täter oder Teilnehmer hat durch eine rechtswidrige Tat oder für sie etwas erlangt"
        facts.obtainedThroughOrForAct [proceeds73Source]], some facts.decisionAt⟩

def benefitsRule (facts : Facts) : Branch Outcome :=
  ⟨"forfeiture-of-benefits-73-2", [benefits73Source, proceeds73Source], facts.actSubject, .benefitsForfeiture,
    .all [decisionGuard facts,
      .fact "Der Betroffene ist Täter oder Teilnehmer" facts.offenderOrParticipant [proceeds73Source],
      .fact "Der Täter oder Teilnehmer hat Nutzungen aus dem Erlangten gezogen"
        facts.drawnBenefitsFromObtained [benefits73Source]], some facts.decisionAt⟩

def substituteSaleRule (facts : Facts) : Branch Outcome :=
  ⟨"substitute-forfeiture-sale-or-replacement-73-3-nr1", [substituteSale73Source, proceeds73Source],
    facts.actSubject, .substituteSaleReplacement,
    .all [decisionGuard facts,
      .fact "Der Betroffene ist Täter oder Teilnehmer" facts.offenderOrParticipant [proceeds73Source],
      .fact "Der Täter oder Teilnehmer hat Gegenstände durch Veräußerung des Erlangten oder als Ersatz für dessen Zerstörung, Beschädigung oder Entziehung erworben"
        facts.acquiredBySaleOrReplacement [substituteSale73Source]], some facts.decisionAt⟩

def substituteRightRule (facts : Facts) : Branch Outcome :=
  ⟨"substitute-forfeiture-obtained-right-73-3-nr2", [substituteRight73Source, proceeds73Source],
    facts.actSubject, .substituteObtainedRight,
    .all [decisionGuard facts,
      .fact "Der Betroffene ist Täter oder Teilnehmer" facts.offenderOrParticipant [proceeds73Source],
      .fact "Der Täter oder Teilnehmer hat Gegenstände auf Grund eines erlangten Rechts erworben"
        facts.acquiredByObtainedRight [substituteRight73Source]], some facts.decisionAt⟩

def extendedRule (facts : Facts) : Branch Outcome :=
  ⟨"extended-forfeiture-73a-1", [extended73aSource, proceeds73Source], facts.actSubject, .extendedForfeiture,
    .all [decisionGuard facts,
      .fact "Eine rechtswidrige Tat ist begangen worden" facts.unlawfulActCommitted73a [extended73aSource],
      .fact "Der Täter oder Teilnehmer hat Gegenstände durch andere rechtswidrige Taten oder für sie erlangt"
        facts.objectObtainedByOtherUnlawfulActs [extended73aSource],
      .fact "Die Gegenstände stehen dem Täter oder Teilnehmer zu" facts.offenderOrParticipant [proceeds73Source]], some facts.decisionAt⟩

def priorOrderRule (facts : Facts) : Branch Outcome :=
  ⟨"prior-order-considered-73a-2", [priorOrder73aSource, extended73aSource], facts.actSubject, .priorOrderConsidered,
    .all [decisionGuard facts,
      .fact "Der Täter oder Teilnehmer hat sich vor der Einziehungsanordnung nach § 73a Abs. 1 an einer anderen rechtswidrigen Tat beteiligt"
        facts.participatedInOtherActBeforeOrder [priorOrder73aSource],
      .fact "Es ist erneut über die Einziehung seiner Gegenstände zu entscheiden"
        facts.renewedForfeitureDecision [priorOrder73aSource],
      .fact "Das Gericht berücksichtigt die bereits ergangene Anordnung"
        facts.priorExtendedOrderConsidered [priorOrder73aSource]], some facts.decisionAt⟩

def otherNr1Rule (facts : Facts) : Branch Outcome :=
  ⟨"forfeiture-other-acted-for-him-73b-nr1", [otherNr1Source], facts.actSubject, .otherActedForHim,
    .all [decisionGuard facts,
      .fact "Der andere ist nicht Täter oder Teilnehmer" facts.otherIsNotOffenderOrParticipant [otherNr1Source],
      .fact "Der andere hat durch die Tat etwas erlangt und der Täter oder Teilnehmer hat für ihn gehandelt"
        facts.otherObtainedOffenderActedForHim [otherNr1Source]], some facts.decisionAt⟩

def otherNr2Rule (facts : Facts) : Branch Outcome :=
  ⟨"forfeiture-other-transferred-73b-nr2", [otherNr2aSource, otherBarrierSource, otherNr1Source],
    facts.actSubject, .otherTransferredNr2,
    .all [decisionGuard facts,
      .fact "Der andere ist nicht Täter oder Teilnehmer" facts.otherIsNotOffenderOrParticipant [otherNr1Source],
      nr2Guard facts, noBarrierGuard facts], some facts.decisionAt⟩

def otherNr3Rule (facts : Facts) : Branch Outcome :=
  ⟨"forfeiture-other-successor-73b-nr3", [otherNr3aSource, otherBarrierSource, otherNr1Source],
    facts.actSubject, .otherTransferredNr3,
    .all [decisionGuard facts,
      .fact "Der andere ist nicht Täter oder Teilnehmer" facts.otherIsNotOffenderOrParticipant [otherNr1Source],
      nr3Guard facts, noBarrierGuard facts], some facts.decisionAt⟩

def otherEquivalentRule (facts : Facts) : Branch Outcome :=
  ⟨"forfeiture-other-equivalent-or-benefits-73b-2",
    [otherEquivalentSource, otherNr2aSource, otherNr3aSource, otherBarrierSource, otherNr1Source],
    facts.actSubject, .otherEquivalentOrBenefits,
    .all [decisionGuard facts,
      .fact "Der andere ist nicht Täter oder Teilnehmer" facts.otherIsNotOffenderOrParticipant [otherNr1Source],
      .any [nr2Guard facts, nr3Guard facts], noBarrierGuard facts,
      .any [.all [.fact "Der andere hat unter den Voraussetzungen des § 73b Abs. 1 Satz 1 Nr. 2 oder Nr. 3 einen Gegenstand erlangt, der dem Wert des Erlangten entspricht"
              facts.otherObtainedEquivalentObject73b [otherEquivalentSource],
            amountEqualsGuard "Der Geldbetrag des Gegenstands entspricht dem Wert des Erlangten"
              facts.obtainedValueCents facts.objectValueCents [otherEquivalentSource]],
        .fact "Der andere hat gezogene Nutzungen erlangt" facts.otherDrewBenefits73b [otherEquivalentSource]]],
    some facts.decisionAt⟩

def otherAcquiredRule (facts : Facts) : Branch Outcome :=
  ⟨"forfeiture-other-acquired-73b-3",
    [otherAcquiredSaleSource, otherAcquiredRightSource, otherNr2aSource, otherNr3aSource, otherBarrierSource, otherNr1Source],
    facts.actSubject, .otherSubstituteAcquired,
    .all [decisionGuard facts,
      .fact "Der andere ist nicht Täter oder Teilnehmer" facts.otherIsNotOffenderOrParticipant [otherNr1Source],
      .any [nr2Guard facts, nr3Guard facts], noBarrierGuard facts,
      .any [.fact "Der andere hat durch Veräußerung des erlangten Gegenstandes oder als Ersatz für dessen Zerstörung, Beschädigung oder Entziehung erworben"
              facts.otherAcquiredBySaleOrReplacement73b [otherAcquiredSaleSource],
        .fact "Der andere hat auf Grund eines erlangten Rechts erworben"
              facts.otherAcquiredByObtainedRight73b [otherAcquiredRightSource]]],
    some facts.decisionAt⟩

def valueProceedsRule (facts : Facts) : Branch Outcome :=
  ⟨"value-forfeiture-proceeds-73c-1", [valueProceeds73cSource], facts.actSubject, .valueProceeds73c,
    .all [decisionGuard facts,
      .any [.fact "Die Einziehung des Erlangten ist wegen seiner Beschaffenheit oder aus einem anderen Grund nicht möglich"
              facts.forfeitureOfObtainedImpossible73c [valueProceeds73cSource],
        .fact "Von der Einziehung eines Ersatzgegenstandes nach § 73 Abs. 3 oder § 73b Abs. 3 wird abgesehen"
              facts.substituteForfeitureWaived73c [valueProceeds73cSource]],
      amountEqualsGuard "Der Geldbetrag entspricht dem Wert des Erlangten"
        facts.obtainedValueCents facts.valueAmountCents [valueProceeds73cSource]], some facts.decisionAt⟩

def valueProceedsBesideRule (facts : Facts) : Branch Outcome :=
  ⟨"value-forfeiture-proceeds-beside-73c-2", [valueProceedsBeside73cSource, valueProceeds73cSource],
    facts.actSubject, .valueProceedsBeside73c,
    .all [decisionGuard facts,
      .fact "Der Wert des eingezogenen Gegenstandes bleibt hinter dem Wert des zunächst Erlangten zurück"
        facts.objectValueFallsShort73c [valueProceedsBeside73cSource],
      shortfallGuard "Geldbetrag und Gegenstandswert entsprechen zusammen dem Wert des zunächst Erlangten"
        facts.obtainedValueCents facts.objectValueCents facts.valueAmountCents [valueProceedsBeside73cSource]],
    some facts.decisionAt⟩

def tatProductRule (facts : Facts) : Branch Outcome :=
  ⟨"tatproduct-forfeiture-74-1", [tatProduct74Source, belonging74Source], facts.actSubject, .tatProductForfeiture,
    .all [decisionGuard facts,
      .fact "Die Tat wurde vorsätzlich begangen" facts.intentionalAct74 [tatProduct74Source],
      .fact "Der Gegenstand wurde durch die vorsätzliche Tat hervorgebracht (Tatprodukt)"
        facts.producedByIntentionalAct74 [tatProduct74Source],
      .fact "Der Gegenstand gehört oder steht zur Zeit der Entscheidung dem Täter oder Teilnehmer"
        facts.belongsToOffenderOrParticipantAtDecision74 [belonging74Source]], some facts.decisionAt⟩

def tatMeansRule (facts : Facts) : Branch Outcome :=
  ⟨"tatmeans-forfeiture-74-1", [tatMeans74Source, belonging74Source], facts.actSubject, .tatMeansForfeiture,
    .all [decisionGuard facts,
      .fact "Die Tat wurde vorsätzlich begangen" facts.intentionalAct74 [tatMeans74Source],
      .fact "Der Gegenstand wurde zu Begehung oder Vorbereitung der Tat gebraucht oder war dazu bestimmt (Tatmittel)"
        facts.usedOrIntendedForCommissionOrPreparation74 [tatMeans74Source],
      .fact "Der Gegenstand gehört oder steht zur Zeit der Entscheidung dem Täter oder Teilnehmer"
        facts.belongsToOffenderOrParticipantAtDecision74 [belonging74Source]], some facts.decisionAt⟩

def tatObjectRule (facts : Facts) : Branch Outcome :=
  ⟨"tatobject-special-provision-74-2", [tatObject74Source, belonging74Source], facts.actSubject, .tatObjectSpecial,
    .all [decisionGuard facts,
      .fact "Die Straftat bezieht sich auf den Gegenstand (Tatobjekt)" facts.actRefersToObject74 [tatObject74Source],
      .fact "Eine besondere Vorschrift bestimmt die Einziehung des Tatobjekts"
        facts.specialProvisionForTatobjekt74 [tatObject74Source],
      .fact "Der Gegenstand gehört oder steht zur Zeit der Entscheidung dem Täter oder Teilnehmer"
        facts.belongsToOffenderOrParticipantAtDecision74 [belonging74Source]], some facts.decisionAt⟩

def forfeiture74aRule (facts : Facts) : Branch Outcome :=
  ⟨"forfeiture-deviating-from-74-3-74a", [lawRefers74aSource, lightContribution74aSource, reprehensibleAcquisition74aSource],
    facts.actSubject, .forfeiture74a,
    .all [decisionGuard facts,
      .fact "Ein Gesetz verweist auf § 74a" facts.lawRefersTo74a [lawRefers74aSource],
      .fact "Der Gegenstand gehört oder steht zur Zeit der Entscheidung dem Dritten"
        facts.objectBelongsToContributorAtDecision74a [lawRefers74aSource],
      .any [.fact "Der Dritte hat mindestens leichtfertig dazu beigetragen, dass der Gegenstand als Tatmittel verwendet worden oder Tatobjekt gewesen ist"
              facts.lightlyContributedToMeansOrObject [lightContribution74aSource],
        .fact "Der Dritte hat den Gegenstand in Kenntnis der einziehungsbegründenden Umstände in verwerflicher Weise erworben"
              facts.reprehensiblyAcquiredWithKnowledge [reprehensibleAcquisition74aSource]]],
    some facts.decisionAt⟩

def securityForfeitureRule (facts : Facts) : Branch Outcome :=
  ⟨"security-forfeiture-74b-1", [security74bSource, noFault74bSource, belongsOther74bSource],
    facts.actSubject, .securityForfeiture,
    .all [decisionGuard facts,
      .fact "Der Gegenstand gefährdet nach Art und Umständen die Allgemeinheit oder es besteht die Gefahr, dass er rechtswidrigen Taten dienen wird"
        facts.dangerToPublicOrUnlawfulUse74b [security74bSource],
      .any [.fact "Der Täter oder Teilnehmer hat ohne Schuld gehandelt"
              facts.offenderActedWithoutFault74b [noFault74bSource],
        .fact "Der Gegenstand gehört oder steht einem anderen als dem Täter oder Teilnehmer"
              facts.objectBelongsToOther74b [belongsOther74bSource]]], some facts.decisionAt⟩

def compensationOtherRule (facts : Facts) : Branch Outcome :=
  ⟨"compensation-other-74b-2", [compOther74bSource, belongsOther74bSource, exclLight74bSource, exclReprehensible74bSource, exclNonCriminal74bSource],
    facts.actSubject, .compensationOther74b,
    .all [decisionGuard facts,
      .fact "Der Gegenstand gehört oder steht einem anderen als dem Täter oder Teilnehmer (§ 74b Abs. 1 Nr. 2)"
        facts.objectBelongsToOther74b [belongsOther74bSource],
      .fact "Der andere wird aus der Staatskasse unter Berücksichtigung des Verkehrswertes angemessen in Geld entschädigt"
        facts.compensationConsideringMarketValue74b [compOther74bSource],
      .deny (exclusionAnyGuard facts)], some facts.decisionAt⟩

def compensationBurdenedRule (facts : Facts) : Branch Outcome :=
  ⟨"compensation-burdened-right-74b-2", [compBurdened74bSource, exclLight74bSource, exclReprehensible74bSource, exclNonCriminal74bSource],
    facts.actSubject, .compensationBurdened74b,
    .all [decisionGuard facts,
      .fact "Der eingezogene Gegenstand ist mit einem Recht eines anderen belastet, das durch die Entscheidung erloschen oder beeinträchtigt ist"
        facts.burdenedRightExtinguishedOrImpaired74b [compBurdened74bSource],
      .fact "Der Belastete wird aus der Staatskasse unter Berücksichtigung des Verkehrswertes angemessen in Geld entschädigt"
        facts.compensationConsideringMarketValue74b [compBurdened74bSource],
      .deny (exclusionAnyGuard facts)], some facts.decisionAt⟩

def noCompensationRule (facts : Facts) : Branch Outcome :=
  ⟨"no-compensation-74b-3", [exclLight74bSource, exclReprehensible74bSource, exclNonCriminal74bSource, hardship74bSource, compOther74bSource],
    facts.actSubject, .noCompensation74b,
    .all [decisionGuard facts,
      .fact "Ein Entschädigungsanspruch nach § 74b Abs. 2 ist betroffen (anderer Eigentümer oder Belasteter)"
        facts.objectBelongsToOther74b [compOther74bSource],
      exclusionAnyGuard facts,
      .deny (.fact "Es wäre eine unbillige Härte, die Entschädigung zu versagen"
        facts.unfairHardship74b [hardship74bSource])], some facts.decisionAt⟩

def compensationHardshipRule (facts : Facts) : Branch Outcome :=
  ⟨"compensation-despite-exclusion-hardship-74b-3", [hardship74bSource, exclLight74bSource, exclReprehensible74bSource, exclNonCriminal74bSource, compOther74bSource],
    facts.actSubject, .compensationHardship74b,
    .all [decisionGuard facts,
      .fact "Ein Entschädigungsanspruch nach § 74b Abs. 2 ist betroffen (anderer Eigentümer oder Belasteter)"
        facts.objectBelongsToOther74b [compOther74bSource],
      exclusionAnyGuard facts,
      .fact "Es wäre eine unbillige Härte, die Entschädigung zu versagen"
        facts.unfairHardship74b [hardship74bSource]], some facts.decisionAt⟩

def valueObject74cRule (facts : Facts) : Branch Outcome :=
  ⟨"value-forfeiture-object-74c-1", [valueObject74cSource, proceeds73Source], facts.actSubject, .valueObject74c,
    .all [decisionGuard facts,
      .fact "Der Betroffene ist Täter oder Teilnehmer" facts.offenderOrParticipant [proceeds73Source],
      .fact "Die Einziehung ist nicht möglich, weil der Täter oder Teilnehmer den Gegenstand veräußert, verbraucht oder auf andere Weise vereitelt hat"
        facts.forfeitureImpossible74c [valueObject74cSource],
      amountEqualsGuard "Der Geldbetrag entspricht dem Wert des Gegenstandes"
        facts.objectValueCents facts.valueAmountCents [valueObject74cSource]], some facts.decisionAt⟩

def valueBurden74cRule (facts : Facts) : Branch Outcome :=
  ⟨"value-forfeiture-burden-beside-74c-2", [valueBeside74cSource, valueBeside74cSentence2Source, proceeds73Source], facts.actSubject, .valueBurdenBeside74c,
    .all [decisionGuard facts,
      .fact "Der Betroffene ist Täter oder Teilnehmer" facts.offenderOrParticipant [proceeds73Source],
      .fact "Der Täter oder Teilnehmer hat den Gegenstand vor der Entscheidung mit dem Recht eines Dritten belastet"
        facts.burdenedWithThirdPartyRightBeforeDecision74c [valueBeside74cSource],
      .fact "Das Erlöschen des Drittrechts kann nicht oder ohne Entschädigung nicht angeordnet werden"
        facts.thirdPartyRightExtinctionBarred74c [valueBeside74cSource],
      amountEqualsGuard "Der Wertersatz bemisst sich nach dem Wert der Belastung"
        facts.burdenValueCents facts.valueAmountCents [valueBeside74cSentence2Source]], some facts.decisionAt⟩

def estimation74cRule (facts : Facts) : Branch Outcome :=
  ⟨"value-estimation-74c-3", [estimation74cSource], facts.actSubject, .valueEstimation74c,
    .all [decisionGuard facts,
      .fact "Der Wert des Gegenstandes und der Belastung kann geschätzt werden"
        facts.valueCanBeEstimated74c [estimation74cSource]], some facts.decisionAt⟩

def copies74dRule (facts : Facts) : Branch Outcome :=
  ⟨"copies-forfeiture-74d-1", [copies74dSource, scope74dSource], facts.actSubject, .copiesForfeiture74d,
    .all [decisionGuard facts,
      .fact "Die vorsätzliche Verbreitung des Inhalts würde den Tatbestand eines Strafgesetzes verwirklichen"
        facts.contentDistributionWouldRealizeOffence74d [copies74dSource],
      .fact "Der Inhalt wurde durch eine rechtswidrige Tat verbreitet oder ist zur Verbreitung bestimmt worden"
        facts.contentSpreadOrIntendedByUnlawfulAct74d [copies74dSource],
      .fact "Die Verkörperungen befinden sich im Besitz der Mitwirkenden, sind öffentlich ausgelegt oder dem Empfänger noch nicht ausgehändigt"
        facts.inScopePossession74dAbs2 [scope74dSource]], some facts.decisionAt⟩

def devices74dRule (facts : Facts) : Branch Outcome :=
  ⟨"devices-made-unusable-74d-1", [devices74dSource, copies74dSource], facts.actSubject, .devicesUnusable74d,
    .all [decisionGuard facts,
      .fact "Die vorsätzliche Verbreitung des Inhalts würde den Tatbestand eines Strafgesetzes verwirklichen"
        facts.contentDistributionWouldRealizeOffence74d [copies74dSource],
      .fact "Der Inhalt wurde durch eine rechtswidrige Tat verbreitet oder ist zur Verbreitung bestimmt worden"
        facts.contentSpreadOrIntendedByUnlawfulAct74d [copies74dSource],
      .fact "Die Vorrichtungen wurden zur Herstellung gebraucht oder waren dazu bestimmt und waren oder sollten Vorlage sein"
        facts.devicesUsedOrTemplate74d [devices74dSource]], some facts.decisionAt⟩

def copiesExtended74dRule (facts : Facts) : Branch Outcome :=
  ⟨"copies-forfeiture-extended-74d-3", [copiesExtended74dSource, possession74dAbs3Nr1Source, prevention74dAbs3Nr2Source], facts.actSubject, .copiesExtended74d,
    .all [decisionGuard facts,
      .fact "Die vorsätzliche Verbreitung des Inhalts würde nur bei Hinzutreten weiterer Tatumstände den Tatbestand verwirklichen"
        facts.contentOnlyWithFurtherCircumstances74dAbs3 [copiesExtended74dSource],
      .fact "Die Verkörperungen und Vorrichtungen befinden sich im Besitz der bezeichneten Personen oder sind von ihnen zur Verbreitung bestimmt (§ 74d Abs. 3 Nr. 1)"
        facts.inPossessionOrIntendedByListedPersons74dAbs3Nr1 [possession74dAbs3Nr1Source],
      .fact "Die Maßnahmen sind erforderlich, um gesetzwidriges Verbreiten durch diese Personen zu verhindern (§ 74d Abs. 3 Nr. 2)"
        facts.preventionNecessary74dAbs3Nr2 [prevention74dAbs3Nr2Source]], some facts.decisionAt⟩

def publicAccess74dRule (facts : Facts) : Branch Outcome :=
  ⟨"public-access-equated-with-distribution-74d-4", [publicAccess74dSource], facts.actSubject, .publicAccessEquated74d,
    .all [decisionGuard facts,
      .fact "Der Inhalt wird der Öffentlichkeit zugänglich gemacht"
        facts.madePubliclyAccessible74dAbs4 [publicAccess74dSource]], some facts.decisionAt⟩

def compensation74dRule (facts : Facts) : Branch Outcome :=
  ⟨"compensation-74d-5", [comp74dSource, comp74dSentence2Source], facts.actSubject, .compensation74d,
    .all [observedTime "Rechtskraft der Entscheidung" facts.legallyFinalAt facts.asOf,
      .fact "Das Eigentum stand zur Zeit der Rechtskraft einem anderen zu oder der Gegenstand war mit einem erloschenen oder beeinträchtigten Recht eines Dritten belastet"
        facts.otherOwnershipAtFinalityOrBurdenedRight74dAbs5 [comp74dSource],
      .fact "Der andere wird aus der Staatskasse unter Berücksichtigung des Verkehrswertes entschädigt; § 74b Abs. 3 gilt entsprechend"
        facts.compensation74dConsideringMarketValue [comp74dSource, comp74dSentence2Source]], some facts.legallyFinalAt⟩

def attribution74eRule (facts : Facts) : Branch Outcome :=
  ⟨"attribution-to-represented-74e", [attribution74eSource], facts.actSubject, .organAttribution74e,
    .all [decisionGuard facts,
      .fact "Die Person handelt als Organ, Vorstand, Gesellschafter, Generalbevollmächtigter, Prokurist, Handlungsbevollmächtigter oder sonst verantwortlich für Leitung, Überwachung oder Kontrolle"
        facts.listedLeadingRole74e [attribution74eSource],
      .fact "Die Handlung würde ihr gegenüber unter den übrigen Voraussetzungen der §§ 74 bis 74c die Einziehung oder den Ausschluss der Entschädigung zulassen"
        facts.actWouldPermitForfeitureOrExcludeCompensation74e [attribution74eSource]], some facts.decisionAt⟩

def disproportionate74fRule (facts : Facts) : Branch Outcome :=
  ⟨"disproportionate-forfeiture-prohibited-74f", [disprop74fSource], facts.actSubject, .disproportionateProhibited74f,
    .all [decisionGuard facts,
      .fact "Die Einziehung ist nicht vorgeschrieben" facts.forfeitureNotPrescribed74f [disprop74fSource],
      .fact "Es liegt ein Fall der §§ 74 oder 74a vor" facts.case74Or74a74f [disprop74fSource],
      .fact "Die Einziehung stünde zur begangenen Tat und zum Vorwurf außer Verhältnis"
        facts.disproportionate74f [disprop74fSource]], some facts.decisionAt⟩

def reservation74fRule (facts : Facts) : Branch Outcome :=
  ⟨"forfeiture-reserved-less-severe-measure-74f", [reservation74fSource], facts.actSubject, .reservationLessSevere74f,
    .all [decisionGuard facts,
      .fact "Es liegt ein Fall der §§ 74 bis 74b oder 74d vor" facts.case74To74bOr74d74f [reservation74fSource],
      .fact "Der Zweck der Einziehung kann auch durch eine weniger einschneidende Maßnahme erreicht werden"
        facts.lessSevereMeasureSuffices74f [reservation74fSource]], some facts.decisionAt⟩

def reservationLiftedRule (facts : Facts) : Branch Outcome :=
  ⟨"reservation-lifted-on-compliance-74f", [compliance74fSource, reservation74fSource, instruction74fSource],
    facts.actSubject, .reservationLifted74f,
    .all [decisionGuard facts,
      .fact "Es liegt ein Fall der §§ 74 bis 74b oder 74d vor" facts.case74To74bOr74d74f [reservation74fSource],
      .fact "Der Zweck der Einziehung kann auch durch eine weniger einschneidende Maßnahme erreicht werden"
        facts.lessSevereMeasureSuffices74f [reservation74fSource],
      instructionAnyGuard facts,
      .fact "Die Anweisung wird befolgt" facts.instructionFollowed74f [compliance74fSource]], some facts.decisionAt⟩

def subsequent74fRule (facts : Facts) : Branch Outcome :=
  ⟨"subsequent-forfeiture-on-noncompliance-74f", [compliance74fSource, reservation74fSource, instruction74fSource],
    facts.actSubject, .subsequentForfeiture74f,
    .all [decisionGuard facts,
      .fact "Es liegt ein Fall der §§ 74 bis 74b oder 74d vor" facts.case74To74bOr74d74f [reservation74fSource],
      .fact "Der Zweck der Einziehung kann auch durch eine weniger einschneidende Maßnahme erreicht werden"
        facts.lessSevereMeasureSuffices74f [reservation74fSource],
      instructionAnyGuard facts,
      .fact "Die Anweisung wird nicht befolgt" facts.instructionNotFollowed74f [compliance74fSource]], some facts.decisionAt⟩

def limitation74fRule (facts : Facts) : Branch Outcome :=
  ⟨"limitation-to-part-74f", [limitation74fSource], facts.actSubject, .limitationToPart74f,
    .all [decisionGuard facts,
      .fact "Die Einziehung ist nicht vorgeschrieben" facts.forfeitureNotPrescribed74f [limitation74fSource],
      .fact "Die Einziehung kann auf einen Teil der Gegenstände beschränkt werden"
        facts.limitationToPartPossible74f [limitation74fSource]], some facts.decisionAt⟩

def unusableReservation74fRule (facts : Facts) : Branch Outcome :=
  ⟨"unusable-making-reservation-correspondingly-74f-2", [unusable74fSource, reservation74fSource, instruction74fSource, devices74dSource],
    facts.actSubject, .unusableReservation74f,
    .all [decisionGuard facts,
      .fact "Es geht um Unbrauchbarmachung von Vorrichtungen nach § 74d Abs. 1 Satz 2 oder Abs. 3"
        facts.devicesUsedOrTemplate74d [devices74dSource],
      .fact "Der Zweck kann auch durch eine weniger einschneidende Maßnahme erreicht werden (§ 74f Abs. 1 Satz 2 entsprechend)"
        facts.lessSevereMeasureSuffices74f [reservation74fSource],
      instructionAnyGuard facts], some facts.decisionAt⟩

def branches (facts : Facts) : List (Branch Outcome) := [
  proceedsRule facts, benefitsRule facts, substituteSaleRule facts, substituteRightRule facts,
  extendedRule facts, priorOrderRule facts, otherNr1Rule facts, otherNr2Rule facts,
  otherNr3Rule facts, otherEquivalentRule facts, otherAcquiredRule facts, valueProceedsRule facts,
  valueProceedsBesideRule facts, tatProductRule facts, tatMeansRule facts, tatObjectRule facts,
  forfeiture74aRule facts, securityForfeitureRule facts, compensationOtherRule facts,
  compensationBurdenedRule facts, noCompensationRule facts, compensationHardshipRule facts,
  valueObject74cRule facts, valueBurden74cRule facts, estimation74cRule facts, copies74dRule facts,
  devices74dRule facts, copiesExtended74dRule facts, publicAccess74dRule facts, compensation74dRule facts,
  attribution74eRule facts, disproportionate74fRule facts, reservation74fRule facts,
  reservationLiftedRule facts, subsequent74fRule facts, limitation74fRule facts,
  unusableReservation74fRule facts ]

/-- Festgestellte unschuldige Vorübertragung sperrt die Nr.-2- und Nr.-3-Zweige. -/
theorem innocentPriorTransfer_blocksNr2Nr3 (facts : Facts)
    (barrier : facts.priorInnocentPaidTransfer73b = .yes) :
    (otherNr2Rule facts).supported = false ∧ (otherNr3Rule facts).supported = false := by
  simp [otherNr2Rule, otherNr3Rule, noBarrierGuard, Branch.supported, Guard.all, Guard.deny,
    Guard.fact, Guard.established, barrier]

/-- Fehlende Zugehörigkeit zur Entscheidungszeit sperrt Tatmittel und Tatprodukt. -/
theorem notBelonging_blocks74 (facts : Facts)
    (belongs : facts.belongsToOffenderOrParticipantAtDecision74 = .no) :
    (tatMeansRule facts).supported = false ∧ (tatProductRule facts).supported = false := by
  simp [tatMeansRule, tatProductRule, Branch.supported, Guard.all, Guard.fact,
    Guard.established, belongs]

/-- Abweichender Geldbetrag wird als Wertersatz des Erlangten widerlegt. -/
theorem valueMismatch_blocks73c (facts : Facts)
    (imp : facts.forfeitureOfObtainedImpossible73c = .yes)
    (obtained : facts.obtainedValueCents = some 25000)
    (value : facts.valueAmountCents = some 20000) :
    (valueProceedsRule facts).supported = false := by
  simp [valueProceedsRule, Branch.supported, Guard.all, Guard.any, Guard.established, Guard.fact,
    Guard.check, amountEqualsGuard, decisionGuard, imp, obtained, value, observedTime]

/-- Leichtfertiger Beitrag sperrt die Entschädigung nach § 74b Abs. 2. -/
theorem lightContribution_blocks74bCompensation (facts : Facts)
    (light : facts.lightlyContributedToMeansOrObject = .yes) :
    (compensationOtherRule facts).supported = false := by
  simp [compensationOtherRule, Branch.supported, Guard.all, Guard.deny, Guard.any,
    Guard.established, Guard.fact, exclusionAnyGuard, light]

private def base : Facts := {
  offenderOrParticipant := .no
  obtainedThroughOrForAct := .no
  drawnBenefitsFromObtained := .no
  acquiredBySaleOrReplacement := .no
  acquiredByObtainedRight := .no
  unlawfulActCommitted73a := .no
  objectObtainedByOtherUnlawfulActs := .no
  participatedInOtherActBeforeOrder := .no
  renewedForfeitureDecision := .no
  priorExtendedOrderConsidered := .no
  otherIsNotOffenderOrParticipant := .no
  otherObtainedOffenderActedForHim := .no
  transferredGratuitouslyOrWithoutLegalGround73b := .no
  transferredWithRecognition73b := .no
  inheritedByOther73b := .no
  compulsoryShareOrLegacy73b := .no
  priorInnocentPaidTransfer73b := .no
  otherObtainedEquivalentObject73b := .no
  otherDrewBenefits73b := .no
  otherAcquiredBySaleOrReplacement73b := .no
  otherAcquiredByObtainedRight73b := .no
  forfeitureOfObtainedImpossible73c := .no
  substituteForfeitureWaived73c := .no
  objectValueFallsShort73c := .no
  intentionalAct74 := .no
  producedByIntentionalAct74 := .no
  usedOrIntendedForCommissionOrPreparation74 := .no
  actRefersToObject74 := .no
  specialProvisionForTatobjekt74 := .no
  belongsToOffenderOrParticipantAtDecision74 := .no
  lawRefersTo74a := .no
  objectBelongsToContributorAtDecision74a := .no
  lightlyContributedToMeansOrObject := .no
  reprehensiblyAcquiredWithKnowledge := .no
  dangerToPublicOrUnlawfulUse74b := .no
  offenderActedWithoutFault74b := .no
  objectBelongsToOther74b := .no
  burdenedRightExtinguishedOrImpaired74b := .no
  compensationConsideringMarketValue74b := .no
  nonCriminalWithdrawalWithoutCompensationLawful74b := .no
  unfairHardship74b := .no
  forfeitureImpossible74c := .no
  burdenedWithThirdPartyRightBeforeDecision74c := .no
  thirdPartyRightExtinctionBarred74c := .no
  valueCanBeEstimated74c := .no
  contentDistributionWouldRealizeOffence74d := .no
  contentSpreadOrIntendedByUnlawfulAct74d := .no
  inScopePossession74dAbs2 := .no
  devicesUsedOrTemplate74d := .no
  contentOnlyWithFurtherCircumstances74dAbs3 := .no
  inPossessionOrIntendedByListedPersons74dAbs3Nr1 := .no
  preventionNecessary74dAbs3Nr2 := .no
  madePubliclyAccessible74dAbs4 := .no
  otherOwnershipAtFinalityOrBurdenedRight74dAbs5 := .no
  compensation74dConsideringMarketValue := .no
  listedLeadingRole74e := .no
  actWouldPermitForfeitureOrExcludeCompensation74e := .no
  forfeitureNotPrescribed74f := .no
  disproportionate74f := .no
  case74Or74a74f := .no
  case74To74bOr74d74f := .no
  lessSevereMeasureSuffices74f := .no
  instructionMakeUnusable74fNr1 := .no
  instructionRemoveFacilitiesOrAlter74fNr2 := .no
  instructionDisposeSpecifiedWay74fNr3 := .no
  instructionFollowed74f := .no
  instructionNotFollowed74f := .no
  limitationToPartPossible74f := .no
  obtainedValueCents := none
  valueAmountCents := none
  objectValueCents := none
  burdenValueCents := none }

private def openBranch (branch : Branch Outcome) : Bool :=
  !branch.supported && !branch.guard.established false

theorem proceedsCases :
    (proceedsRule { base with offenderOrParticipant := .yes, obtainedThroughOrForAct := .yes }).supported = true ∧
    (proceedsRule { base with offenderOrParticipant := .yes, obtainedThroughOrForAct := .no }).supported = false ∧
    openBranch (proceedsRule { base with offenderOrParticipant := .yes, obtainedThroughOrForAct := .unknown }) = true ∧
    (benefitsRule { base with offenderOrParticipant := .yes, drawnBenefitsFromObtained := .yes }).supported = true ∧
    (substituteSaleRule { base with offenderOrParticipant := .yes, acquiredBySaleOrReplacement := .yes }).supported = true ∧
    (substituteRightRule { base with offenderOrParticipant := .yes, acquiredByObtainedRight := .yes }).supported = true ∧
    (extendedRule { base with unlawfulActCommitted73a := .yes, objectObtainedByOtherUnlawfulActs := .yes, offenderOrParticipant := .yes }).supported = true ∧
    (extendedRule { base with unlawfulActCommitted73a := .yes, objectObtainedByOtherUnlawfulActs := .yes, offenderOrParticipant := .no }).supported = false ∧
    (priorOrderRule { base with participatedInOtherActBeforeOrder := .yes, renewedForfeitureDecision := .yes, priorExtendedOrderConsidered := .yes }).supported = true ∧
    (priorOrderRule { base with participatedInOtherActBeforeOrder := .yes, renewedForfeitureDecision := .yes, priorExtendedOrderConsidered := .no }).supported = false := by
  decide

theorem otherPersonsCases :
    (otherNr1Rule { base with otherIsNotOffenderOrParticipant := .yes, otherObtainedOffenderActedForHim := .yes }).supported = true ∧
    (otherNr2Rule { base with otherIsNotOffenderOrParticipant := .yes, transferredGratuitouslyOrWithoutLegalGround73b := .yes }).supported = true ∧
    (otherNr2Rule { base with otherIsNotOffenderOrParticipant := .yes, transferredWithRecognition73b := .yes }).supported = true ∧
    (otherNr2Rule { base with otherIsNotOffenderOrParticipant := .yes, transferredGratuitouslyOrWithoutLegalGround73b := .yes, priorInnocentPaidTransfer73b := .yes }).supported = false ∧
    (otherNr3Rule { base with otherIsNotOffenderOrParticipant := .yes, inheritedByOther73b := .yes }).supported = true ∧
    (otherNr3Rule { base with otherIsNotOffenderOrParticipant := .yes, compulsoryShareOrLegacy73b := .yes }).supported = true ∧
    openBranch (otherNr3Rule { base with otherIsNotOffenderOrParticipant := .yes, inheritedByOther73b := .unknown }) = true ∧
    (otherEquivalentRule { base with otherIsNotOffenderOrParticipant := .yes, transferredWithRecognition73b := .yes, otherObtainedEquivalentObject73b := .yes, obtainedValueCents := some 50000, objectValueCents := some 50000 }).supported = true ∧
    (otherEquivalentRule { base with otherIsNotOffenderOrParticipant := .yes, transferredWithRecognition73b := .yes, otherObtainedEquivalentObject73b := .yes, obtainedValueCents := some 50000, objectValueCents := some 40000 }).supported = false ∧
    (otherEquivalentRule { base with otherIsNotOffenderOrParticipant := .yes, inheritedByOther73b := .yes, otherDrewBenefits73b := .yes }).supported = true ∧
    (otherAcquiredRule { base with otherIsNotOffenderOrParticipant := .yes, inheritedByOther73b := .yes, otherAcquiredBySaleOrReplacement73b := .yes }).supported = true ∧
    (otherAcquiredRule { base with otherIsNotOffenderOrParticipant := .yes, inheritedByOther73b := .yes, otherAcquiredByObtainedRight73b := .yes }).supported = true := by
  decide

theorem valueCases :
    (valueProceedsRule { base with forfeitureOfObtainedImpossible73c := .yes, obtainedValueCents := some 25000, valueAmountCents := some 25000 }).supported = true ∧
    (valueProceedsRule { base with substituteForfeitureWaived73c := .yes, obtainedValueCents := some 1000, valueAmountCents := some 1000 }).supported = true ∧
    (valueProceedsRule { base with forfeitureOfObtainedImpossible73c := .yes, obtainedValueCents := some 25000, valueAmountCents := some 20000 }).supported = false ∧
    openBranch (valueProceedsRule { base with forfeitureOfObtainedImpossible73c := .yes }) = true ∧
    (valueProceedsBesideRule { base with objectValueFallsShort73c := .yes, obtainedValueCents := some 30000, objectValueCents := some 10000, valueAmountCents := some 20000 }).supported = true ∧
    (valueProceedsBesideRule { base with objectValueFallsShort73c := .yes, obtainedValueCents := some 30000, objectValueCents := some 10000, valueAmountCents := some 25000 }).supported = false ∧
    (valueObject74cRule { base with offenderOrParticipant := .yes, forfeitureImpossible74c := .yes, objectValueCents := some 80000, valueAmountCents := some 80000 }).supported = true ∧
    (valueObject74cRule { base with offenderOrParticipant := .yes, forfeitureImpossible74c := .yes, objectValueCents := some 80000, valueAmountCents := some 70000 }).supported = false ∧
    (valueBurden74cRule { base with offenderOrParticipant := .yes, burdenedWithThirdPartyRightBeforeDecision74c := .yes, thirdPartyRightExtinctionBarred74c := .yes, burdenValueCents := some 30000, valueAmountCents := some 30000 }).supported = true ∧
    (valueBurden74cRule { base with offenderOrParticipant := .yes, burdenedWithThirdPartyRightBeforeDecision74c := .yes, thirdPartyRightExtinctionBarred74c := .yes, burdenValueCents := some 30000, valueAmountCents := some 80000 }).supported = false ∧
    (estimation74cRule { base with valueCanBeEstimated74c := .yes }).supported = true := by
  decide

theorem objectCases :
    (tatProductRule { base with intentionalAct74 := .yes, producedByIntentionalAct74 := .yes, belongsToOffenderOrParticipantAtDecision74 := .yes }).supported = true ∧
    (tatMeansRule { base with intentionalAct74 := .yes, usedOrIntendedForCommissionOrPreparation74 := .yes, belongsToOffenderOrParticipantAtDecision74 := .yes }).supported = true ∧
    (tatMeansRule { base with intentionalAct74 := .yes, usedOrIntendedForCommissionOrPreparation74 := .yes, belongsToOffenderOrParticipantAtDecision74 := .no }).supported = false ∧
    (tatObjectRule { base with actRefersToObject74 := .yes, specialProvisionForTatobjekt74 := .yes, belongsToOffenderOrParticipantAtDecision74 := .yes }).supported = true ∧
    (forfeiture74aRule { base with lawRefersTo74a := .yes, objectBelongsToContributorAtDecision74a := .yes, lightlyContributedToMeansOrObject := .yes }).supported = true ∧
    (forfeiture74aRule { base with lawRefersTo74a := .yes, objectBelongsToContributorAtDecision74a := .yes, reprehensiblyAcquiredWithKnowledge := .yes }).supported = true ∧
    (forfeiture74aRule { base with lawRefersTo74a := .no, objectBelongsToContributorAtDecision74a := .yes, lightlyContributedToMeansOrObject := .yes }).supported = false ∧
    (securityForfeitureRule { base with dangerToPublicOrUnlawfulUse74b := .yes, offenderActedWithoutFault74b := .yes }).supported = true ∧
    (securityForfeitureRule { base with dangerToPublicOrUnlawfulUse74b := .yes, objectBelongsToOther74b := .yes }).supported = true ∧
    (compensationOtherRule { base with objectBelongsToOther74b := .yes, compensationConsideringMarketValue74b := .yes }).supported = true ∧
    (compensationOtherRule { base with objectBelongsToOther74b := .yes, compensationConsideringMarketValue74b := .yes, lightlyContributedToMeansOrObject := .yes }).supported = false ∧
    (compensationBurdenedRule { base with burdenedRightExtinguishedOrImpaired74b := .yes, compensationConsideringMarketValue74b := .yes }).supported = true ∧
    (noCompensationRule { base with objectBelongsToOther74b := .yes, lightlyContributedToMeansOrObject := .yes }).supported = true ∧
    (noCompensationRule { base with objectBelongsToOther74b := .yes, lightlyContributedToMeansOrObject := .yes, unfairHardship74b := .yes }).supported = false ∧
    (compensationHardshipRule { base with objectBelongsToOther74b := .yes, lightlyContributedToMeansOrObject := .yes, unfairHardship74b := .yes }).supported = true := by
  decide

theorem contentsAndProportionalityCases :
    (copies74dRule { base with contentDistributionWouldRealizeOffence74d := .yes, contentSpreadOrIntendedByUnlawfulAct74d := .yes, inScopePossession74dAbs2 := .yes }).supported = true ∧
    (copies74dRule { base with contentDistributionWouldRealizeOffence74d := .yes, contentSpreadOrIntendedByUnlawfulAct74d := .yes, inScopePossession74dAbs2 := .no }).supported = false ∧
    (devices74dRule { base with contentDistributionWouldRealizeOffence74d := .yes, contentSpreadOrIntendedByUnlawfulAct74d := .yes, devicesUsedOrTemplate74d := .yes }).supported = true ∧
    (copiesExtended74dRule { base with contentOnlyWithFurtherCircumstances74dAbs3 := .yes, inPossessionOrIntendedByListedPersons74dAbs3Nr1 := .yes, preventionNecessary74dAbs3Nr2 := .yes }).supported = true ∧
    (copiesExtended74dRule { base with contentOnlyWithFurtherCircumstances74dAbs3 := .yes, inPossessionOrIntendedByListedPersons74dAbs3Nr1 := .yes, preventionNecessary74dAbs3Nr2 := .no }).supported = false ∧
    (publicAccess74dRule { base with madePubliclyAccessible74dAbs4 := .yes }).supported = true ∧
    (compensation74dRule { base with otherOwnershipAtFinalityOrBurdenedRight74dAbs5 := .yes, compensation74dConsideringMarketValue := .yes }).supported = true ∧
    (attribution74eRule { base with listedLeadingRole74e := .yes, actWouldPermitForfeitureOrExcludeCompensation74e := .yes }).supported = true ∧
    (attribution74eRule { base with listedLeadingRole74e := .yes, actWouldPermitForfeitureOrExcludeCompensation74e := .no }).supported = false ∧
    (disproportionate74fRule { base with forfeitureNotPrescribed74f := .yes, case74Or74a74f := .yes, disproportionate74f := .yes }).supported = true ∧
    (reservation74fRule { base with case74To74bOr74d74f := .yes, lessSevereMeasureSuffices74f := .yes }).supported = true ∧
    (reservationLiftedRule { base with case74To74bOr74d74f := .yes, lessSevereMeasureSuffices74f := .yes, instructionMakeUnusable74fNr1 := .yes, instructionFollowed74f := .yes }).supported = true ∧
    (subsequent74fRule { base with case74To74bOr74d74f := .yes, lessSevereMeasureSuffices74f := .yes, instructionRemoveFacilitiesOrAlter74fNr2 := .yes, instructionNotFollowed74f := .yes }).supported = true ∧
    (limitation74fRule { base with forfeitureNotPrescribed74f := .yes, limitationToPartPossible74f := .yes }).supported = true ∧
    (unusableReservation74fRule { base with devicesUsedOrTemplate74d := .yes, lessSevereMeasureSuffices74f := .yes, instructionDisposeSpecifiedWay74fNr3 := .yes }).supported = true := by
  decide

private def exampleCase (id description : String) (facts : Facts) : PackageCase :=
  { id, description, findings := (branches facts).map (Branch.map Outcome.text), asOf := some facts.asOf }

def package : Package := {
  id := "forfeiture"
  title := "Einziehung von Taterträgen, Tatprodukten und Tatmitteln (§§ 73 bis 74f StGB)"
  cases := [
    exampleCase "fo-proceeds-73-1"
      "Der Täter hat durch eine rechtswidrige Tat 1000 Euro erlangt."
      { base with offenderOrParticipant := .yes, obtainedThroughOrForAct := .yes, obtainedValueCents := some 100000 },
    exampleCase "fo-benefits-and-substitute-73"
      "Der Teilnehmer hat Nutzungen gezogen und Gegenstände durch Veräußerung des Erlangten sowie auf Grund eines erlangten Rechts erworben."
      { base with offenderOrParticipant := .yes, drawnBenefitsFromObtained := .yes, acquiredBySaleOrReplacement := .yes, acquiredByObtainedRight := .yes },
    exampleCase "fo-no-proceeds-refuted"
      "Der Täter hat durch die Tat ausdrücklich nichts erlangt."
      { base with offenderOrParticipant := .yes, obtainedThroughOrForAct := .no },
    exampleCase "fo-proceeds-open"
      "Ob der Täter durch die Tat etwas erlangt hat, ist ungeklärt."
      { base with offenderOrParticipant := .yes, obtainedThroughOrForAct := .unknown },
    exampleCase "fo-extended-73a"
      "Eine rechtswidrige Tat ist begangen; Gegenstände des Täters stammen aus anderen rechtswidrigen Taten, die frühere Anordnung wird berücksichtigt."
      { base with unlawfulActCommitted73a := .yes, objectObtainedByOtherUnlawfulActs := .yes, offenderOrParticipant := .yes, participatedInOtherActBeforeOrder := .yes, renewedForfeitureDecision := .yes, priorExtendedOrderConsidered := .yes },
    exampleCase "fo-other-acted-for-him-73b-nr1"
      "Ein anderer hat durch die Tat etwas erlangt und der Täter hat für ihn gehandelt."
      { base with otherIsNotOffenderOrParticipant := .yes, otherObtainedOffenderActedForHim := .yes },
    exampleCase "fo-other-gratuitous-73b-nr2"
      "Dem anderen wurde das Erlangte unentgeltlich übertragen; eine unschuldige Vorübertragung ist nicht festgestellt."
      { base with otherIsNotOffenderOrParticipant := .yes, transferredGratuitouslyOrWithoutLegalGround73b := .yes },
    exampleCase "fo-other-innocent-prior-blocks-73b"
      "Der andere ist Erbe, doch das Erlangte wurde zuvor einem Unwissenden entgeltlich mit rechtlichem Grund übertragen."
      { base with otherIsNotOffenderOrParticipant := .yes, inheritedByOther73b := .yes, priorInnocentPaidTransfer73b := .yes },
    exampleCase "fo-other-inherited-73b-nr3"
      "Das Erlangte ist auf den anderen als Erben übergegangen."
      { base with otherIsNotOffenderOrParticipant := .yes, inheritedByOther73b := .yes },
    exampleCase "fo-other-knowing-equivalent-73b"
      "Einem anderen wurde das Erlangte mit Erkennen übertragen; er erlangte einen gleichwertigen Gegenstand und Nutzungen daneben."
      { base with otherIsNotOffenderOrParticipant := .yes, transferredWithRecognition73b := .yes, otherObtainedEquivalentObject73b := .yes, otherDrewBenefits73b := .yes, obtainedValueCents := some 50000, objectValueCents := some 50000, otherAcquiredBySaleOrReplacement73b := .yes },
    exampleCase "fo-value-proceeds-equal-73c"
      "Die Einziehung des Erlangten ist unmöglich; der Geldbetrag von 250 Euro entspricht dem Wert des Erlangten."
      { base with offenderOrParticipant := .yes, obtainedThroughOrForAct := .yes, forfeitureOfObtainedImpossible73c := .yes, obtainedValueCents := some 25000, valueAmountCents := some 25000 },
    exampleCase "fo-value-proceeds-mismatch-73c"
      "Die Einziehung des Erlangten ist unmöglich; der Geldbetrag von 200 Euro entspricht nicht dem Wert von 250 Euro."
      { base with forfeitureOfObtainedImpossible73c := .yes, obtainedValueCents := some 25000, valueAmountCents := some 20000 },
    exampleCase "fo-value-proceeds-shortfall-73c"
      "Neben einem Gegenstand im Wert von 100 Euro bleibt ein Geldbetrag von 200 Euro zum Wert des Erlangten von 300 Euro offen."
      { base with objectValueFallsShort73c := .yes, obtainedValueCents := some 30000, objectValueCents := some 10000, valueAmountCents := some 20000 },
    exampleCase "fo-tatmittel-and-tatprodukt-74"
      "Eine vorsätzliche Tat brachte Gegenstände hervor und bediente sich eines Tatmittels; beide gehören dem Täter zur Entscheidungszeit."
      { base with intentionalAct74 := .yes, producedByIntentionalAct74 := .yes, usedOrIntendedForCommissionOrPreparation74 := .yes, belongsToOffenderOrParticipantAtDecision74 := .yes, actRefersToObject74 := .yes, specialProvisionForTatobjekt74 := .yes },
    exampleCase "fo-tatmittel-not-owned-74-abs3"
      "Das Tatmittel gehört zur Entscheidungszeit ausdrücklich nicht dem Täter."
      { base with intentionalAct74 := .yes, usedOrIntendedForCommissionOrPreparation74 := .yes, belongsToOffenderOrParticipantAtDecision74 := .no },
    exampleCase "fo-74a-light-contribution"
      "Ein Gesetz verweist auf § 74a; der Eigentümer hat mindestens leichtfertig zur Verwendung als Tatmittel beigetragen."
      { base with lawRefersTo74a := .yes, objectBelongsToContributorAtDecision74a := .yes, lightlyContributedToMeansOrObject := .yes },
    exampleCase "fo-security-no-fault-74b"
      "Der Gegenstand gefährdet die Allgemeinheit; der Täter handelte ohne Schuld."
      { base with dangerToPublicOrUnlawfulUse74b := .yes, offenderActedWithoutFault74b := .yes },
    exampleCase "fo-security-other-compensation-74b"
      "Der gefährliche Gegenstand gehört einem anderen; dieser und der Belastete werden unter Berücksichtigung des Verkehrswertes entschädigt."
      { base with dangerToPublicOrUnlawfulUse74b := .yes, objectBelongsToOther74b := .yes, burdenedRightExtinguishedOrImpaired74b := .yes, compensationConsideringMarketValue74b := .yes },
    exampleCase "fo-security-no-compensation-74b"
      "Der andere Eigentümer trug mindestens leichtfertig bei; eine unbillige Härte liegt nicht vor."
      { base with dangerToPublicOrUnlawfulUse74b := .yes, objectBelongsToOther74b := .yes, compensationConsideringMarketValue74b := .yes, lightlyContributedToMeansOrObject := .yes },
    exampleCase "fo-security-hardship-74b"
      "Der andere Eigentümer trug leichtfertig bei, doch die Versagung der Entschädigung wäre eine unbillige Härte."
      { base with dangerToPublicOrUnlawfulUse74b := .yes, objectBelongsToOther74b := .yes, compensationConsideringMarketValue74b := .yes, lightlyContributedToMeansOrObject := .yes, unfairHardship74b := .yes },
    exampleCase "fo-value-object-74c"
      "Der Täter veräußerte den Gegenstand; der Geldbetrag von 800 Euro entspricht seinem Wert und kann geschätzt werden."
      { base with offenderOrParticipant := .yes, forfeitureImpossible74c := .yes, objectValueCents := some 80000, valueAmountCents := some 80000, valueCanBeEstimated74c := .yes },
    exampleCase "fo-value-burden-74c-abs2"
      "Der Gegenstand wurde mit einem Drittrecht belastet, dessen Erlöschen nur mit Entschädigung möglich ist; der Wertersatz entspricht der Belastung."
      { base with offenderOrParticipant := .yes, burdenedWithThirdPartyRightBeforeDecision74c := .yes, thirdPartyRightExtinctionBarred74c := .yes, burdenValueCents := some 30000, valueAmountCents := some 30000 },
    exampleCase "fo-copies-74d"
      "Verkörperungen eines Inhalts im Besitz der Mitwirkenden werden eingezogen, Vorrichtungen unbrauchbar gemacht, der Inhalt öffentlich zugänglich gemacht und die Unbrauchbarmachung vorbehalten."
      { base with contentDistributionWouldRealizeOffence74d := .yes, contentSpreadOrIntendedByUnlawfulAct74d := .yes, inScopePossession74dAbs2 := .yes, devicesUsedOrTemplate74d := .yes, madePubliclyAccessible74dAbs4 := .yes, lessSevereMeasureSuffices74f := .yes, instructionDisposeSpecifiedWay74fNr3 := .yes },
    exampleCase "fo-copies-abs3-and-compensation-74d"
      "Der Inhalt wäre nur mit weiteren Umständen strafbar; die Maßnahmen sind erforderlich und ein anderer Eigentümer wird entschädigt."
      { base with contentOnlyWithFurtherCircumstances74dAbs3 := .yes, inPossessionOrIntendedByListedPersons74dAbs3Nr1 := .yes, preventionNecessary74dAbs3Nr2 := .yes, otherOwnershipAtFinalityOrBurdenedRight74dAbs5 := .yes, compensation74dConsideringMarketValue := .yes },
    exampleCase "fo-organ-attribution-74e"
      "Ein vertretungsberechtigtes Organ handelte so, dass die Einziehung gegenüber ihm zulässig wäre."
      { base with listedLeadingRole74e := .yes, actWouldPermitForfeitureOrExcludeCompensation74e := .yes },
    exampleCase "fo-disproportionate-74f"
      "Die Einziehung ist nicht vorgeschrieben und stünde in einem Fall des § 74 außer Verhältnis; sie kann auf einen Teil beschränkt werden."
      { base with forfeitureNotPrescribed74f := .yes, case74Or74a74f := .yes, disproportionate74f := .yes, limitationToPartPossible74f := .yes },
    exampleCase "fo-reservation-complied-74f"
      "In einem Fall des § 74 genügt eine weniger einschneidende Anweisung; sie wird befolgt und der Vorbehalt aufgehoben."
      { base with case74To74bOr74d74f := .yes, lessSevereMeasureSuffices74f := .yes, instructionMakeUnusable74fNr1 := .yes, instructionFollowed74f := .yes },
    exampleCase "fo-reservation-not-followed-74f"
      "Die Anweisung, Einrichtungen zu beseitigen, wird nicht befolgt; die Einziehung wird nachträglich angeordnet."
      { base with case74To74bOr74d74f := .yes, lessSevereMeasureSuffices74f := .yes, instructionRemoveFacilitiesOrAlter74fNr2 := .yes, instructionNotFollowed74f := .yes },
    exampleCase "fo-amount-open-73c"
      "Die Einziehung des Erlangten ist unmöglich, aber weder sein Wert noch der Geldbetrag ist festgestellt."
      { base with forfeitureOfObtainedImpossible73c := .yes }] }

end GermanLegalLean.StGB.Forfeiture
