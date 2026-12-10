import GermanLegalLean.Statutes.BGB.ContinuedCommunityAssets

namespace GermanLegalLean.BGB.ContinuedCommunitySuccession

open FamilySupport ContinuedCommunityEntry ContinuedCommunityRefusal ContinuedCommunityAssets
open KinshipAndParentage (Event)

abbrev excludedSource := "bgb.1490.1.participating-descendants-share-not-in-their-estate"
abbrev replacementSource := "bgb.1490.2.eligible-descendants-replace-deceased-participant"
abbrev accretionSource := "bgb.1490.3.remaining-participating-descendants-acquire-share-by-accretion"
abbrev survivingSource := "bgb.1490.3.surviving-spouse-acquires-share-if-no-participating-descendant-remains"
abbrev waiverSource := "bgb.1491.1.1.participating-descendant-may-waive-own-share"
abbrev courtDeclarationSource := "bgb.1491.1.2.court-declaration-in-publicly-certified-form"
abbrev notificationSource := "bgb.1491.1.3.probate-court-should-notify-survivor-and-other-participants"
abbrev contractSource := "bgb.1491.2.1.contract-with-survivor-and-all-other-participating-descendants"
abbrev notarizationSource := "bgb.1491.2.2.waiver-contract-requires-notarial-record"
abbrev familyApprovalSource := "bgb.1491.3.1.family-court-approval-when-parental-custody-or-guardianship"
abbrev careApprovalSource := "bgb.1491.3.2.supervisory-court-approval-when-carer-waives"
abbrev fictionalExitSource := "bgb.1491.4.1.waiver-has-effects-of-death-without-descendants"

inductive ParticipationOrigin where
  | atFirstDeath
  | earlierReplacement (replacedShare : String) (cameIn : Event) (initialStatutorySuccessionToShareEstablished : Evidence)
  | unknown | disputed
  deriving Repr

structure ContinuedInterest where
  pool : String
  person : String
  share : String
  origin : ParticipationOrigin
  heldThisShareAtTime : Evidence := .unknown
  deriving Repr

def ContinuedInterest.qualified (r : ContinuedInterest) (c : ActiveContinuation) (atTime : Tick) (source : String) : Guard := .all [
  c.opened,
  .check "Teilnahme, Person und Anteil sind genau dieser fortgesetzten Gütergemeinschaft zugeordnet"
    (r.pool == c.continuedPool && !r.share.isEmpty && !r.person.isEmpty &&
      r.person != c.review.death.survivor && r.person != c.review.death.whoDied && atTime ≤ c.review.death.assessedAt),
  fact source "Der konkret bezeichnete Abkömmling war im maßgeblichen Zeitpunkt Inhaber gerade dieses Anteils"
    r.heldThisShareAtTime,
  match r.origin with
  | .atFirstDeath => c.participant r.person source
  | .earlierReplacement formerMember cameIn proved => .all [
    .check "Der konkret ersetzte Anteil ist bezeichnet" (!formerMember.isEmpty && formerMember == r.share),
    cameIn.byCutoff source "Der frühere Eintritt anstelle eines anderen anteilsberechtigten Abkömmlings ist zeitlich festgestellt" atTime,
    fact source "Der Abkömmling hat den konkret bezeichneten Anteil früher auf dem gesetzlich zugeordneten Weg erlangt" proved]
  | .unknown => gap source "Erste Beteiligung oder früherer Eintritt anstelle eines anteilsberechtigten Abkömmlings sind rechtlich geprüft"
  | .disputed => fact source "Die Herkunft der Beteiligung am konkret bezeichneten Anteil ist streitig" .disputed]

structure InterestRoster where
  confirmed : List ContinuedInterest
  allRemainingLegallyIdentified : Evidence := .unknown
  deriving Repr

def InterestRoster.people (r : InterestRoster) : List String := (r.confirmed.map (·.person)).eraseDups

def InterestRoster.forPerson (r : InterestRoster) (c : ActiveContinuation) (excluded : String) (time : Tick)
    (person source : String) : Guard :=
  let applicable := r.confirmed.filter (·.person == person)
  if excluded == person then .bottom
  else if applicable.isEmpty then
    if r.allRemainingLegallyIdentified == .yes then .bottom
    else gap source "Die konkrete Person ist als fortbestehender anteilsberechtigter Beteiligter geprüft"
  else
    let shares := (applicable.map (·.share)).eraseDups
    .any (shares.map fun share =>
      let checks := (applicable.filter (·.share == share)).map (fun position => position.qualified c time source)
      if checks.any (·.established) && checks.any (·.established false) then
        fact source "Zur fortbestehenden Beteiligung derselben Person am selben Anteil liegen widersprüchliche Belege vor" .disputed
      else .any checks)

def InterestRoster.anyRemaining (r : InterestRoster) (c : ActiveContinuation) (excluded : String) (time : Tick)
    (source : String) : Guard :=
  .any ((r.people.map (fun person => r.forPerson c excluded time person source)) ++ [
    if r.allRemainingLegallyIdentified == .yes then .bottom
    else if r.allRemainingLegallyIdentified == .disputed then
      fact source "Vollständige Zusammensetzung des Kreises der noch Beteiligten ist streitig" .disputed
    else gap source "Der Kreis aller verbleibenden anteilsberechtigten Abkömmlinge ist vollständig erschlossen"])

structure SubstituteDescendant where
  person : String
  ancestor : String
  legallyDescendsFromDepartingParticipant : Evidence := .unknown
  wouldBeEntitledIfDepartingHadNotSurvivedOriginalDeath : Evidence := .unknown
  legallyLeftBehindAtDepartingParticipantsDeath : Evidence := .unknown
  deriving Repr

inductive SubstitutionFile where
  | candidateList (candidates : List SubstituteDescendant) (completeForThisStem : Evidence)
  | calculated (facts : IntestateSuccession.Facts) (candidates : List SubstituteDescendant)
      (completeForThisStem : Evidence) (statutoryHypothesisEstablished : Evidence)
  | deathWithoutDescendantsEstablished
  | treatedAsNoDescendantsForWaiver
  | unknown | disputed
  deriving Repr

structure DescendantExit where
  context : ActiveContinuation
  previous : ContinuedInterest
  triggered : Event
  continuedCommunityStillActiveAtExit : Evidence := .unknown
  orderWithinSameTickAsFirstDeath : Evidence := .unknown
  priorPositions : InterestRoster
  deriving Repr

def DescendantExit.bound (r : DescendantExit) (source : String) : Guard :=
  let c := r.context
  let d := c.review.death
  .all [c.opened,r.triggered.byCutoff source "Das Recht und die maßgebliche Veränderung sind zeitlich zugeordnet"
      d.assessedAt,
    fact source "Genau diese fortgesetzte Gütergemeinschaft bestand im Zeitpunkt des Ausscheidens weiterhin"
      r.continuedCommunityStillActiveAtExit,
    match r.triggered.time,d.died.time with
    | some exit,some first =>
      .all [r.previous.qualified c exit source,
        if exit == first then
          fact source "Die bezeichnete Person schied innerhalb derselben Zeitmarke erst nach Eintritt der fortgesetzten Gütergemeinschaft aus"
            r.orderWithinSameTickAsFirstDeath
        else .check "Das Ausscheiden folgt auf den Tod des zuerst verstorbenen Ehegatten" (first < exit)]
    | _,_ => gap source "Der ursprüngliche Eintritt, der damalige Anteil und das spätere Ausscheiden sind zeitlich eingeordnet"]

def SubstituteDescendant.relation (d : SubstituteDescendant) (r : DescendantExit) : Guard := .all [
  .check "Nachrückender und ausscheidender Abkömmling sind namentlich bestimmt und unmittelbar dieser Erbfrage zugeordnet"
    (d.ancestor == r.previous.person && !d.person.isEmpty && d.person != d.ancestor &&
      d.person != r.context.review.death.survivor && d.person != r.context.review.death.whoDied),
  fact replacementSource "Die Person ist rechtlich Abkömmling der gerade ausgeschiedenen anteilsberechtigten Person"
    d.legallyDescendsFromDepartingParticipant,
  fact replacementSource "Die Person ist im späteren konkreten Todeszeitpunkt rechtlich unter den hinterlassenen Abkömmlingen dieses Stammvertreters"
    d.legallyLeftBehindAtDepartingParticipantsDeath]

def SubstituteDescendant.eligible (d : SubstituteDescendant) (r : DescendantExit) : Guard := .all [
  d.relation r,
  fact replacementSource "Dieser Abkömmling wäre anteilsberechtigt, wenn der ausgefallene Stammvertreter den zuerst verstorbenen Ehegatten nicht überlebt hätte"
    d.wouldBeEntitledIfDepartingHadNotSurvivedOriginalDeath]

def SubstituteDescendant.calculated (d : SubstituteDescendant) (r : DescendantExit) (f : IntestateSuccession.Facts)
    (legalHypothesis : Evidence) : Guard :=
  let origin := r.context.review.death
  if f.context.decedent != origin.whoDied || f.context.estate != origin.estateId ||
      origin.died.time != some f.context.fallAt then
    gap replacementSource "Die hypothetische gesetzliche Erbfolgeberechnung betrifft den ursprünglichen Todesfall"
  else .all [d.relation r,
    fact replacementSource "Die bezeichnete Berechnung bildet die gesetzliche Vergleichslage für diesen ausgeschiedenen Stammvertreter ab"
      legalHypothesis,
    (match f.family.person r.previous.person with
    | some person =>
      match person.life.atFall with
      | .predeceased => .top
      | _ => gap replacementSource "Die Vergleichsberechnung setzt den ausgeschiedenen Stammvertreter beim ursprünglichen Erbfall als vorverstorben ein"
    | none => gap replacementSource "Der konkret ausgeschiedene Stammvertreter ist in der Gegenrechnung erfasst"),
    match f.shares with
    | some calculated =>
      let elected := calculated.any (·.person == d.person)
      let separate := d.wouldBeEntitledIfDepartingHadNotSurvivedOriginalDeath
      if separate == .disputed || (elected && separate == .no) || (!elected && separate == .yes) then
        fact replacementSource "Einzelfeststellung und Gegenrechnung zur konkret nachrückenden Person widersprechen sich" .disputed
      else .check "Der konkrete Abkömmling ist in der hypothetischen gesetzlichen Berechnung berufen" elected
    | none => gap replacementSource "Die hypothetisch gesetzliche Erbfolge ist für den geprüften Stamm vollständig berechnet"]

def SubstitutionFile.merge (checks : List Guard) : Guard :=
  if checks.any (·.established) && checks.any (·.established false) then
    fact replacementSource "Zur konkreten nachrückenden Person werden gegenläufige Feststellungen geführt" .disputed
  else .any checks

def SubstitutionFile.single (s : SubstitutionFile) (r : DescendantExit) (person : String) : Guard :=
  let matching := fun (candidates : List SubstituteDescendant) => candidates.filter (·.person == person)
  let absence := fun complete => if complete == .yes then .bottom
    else gap replacementSource "Die konkrete Person ist im maßgeblichen Stamm zugeordnet"
  match s with
  | .candidateList candidates complete =>
    let found := matching candidates
    if found.isEmpty then absence complete else SubstitutionFile.merge (found.map (·.eligible r))
  | .calculated facts candidates complete legalHypothesis =>
    let found := matching candidates
    if found.isEmpty then absence complete
    else SubstitutionFile.merge (found.map fun person => person.calculated r facts legalHypothesis)
  | .deathWithoutDescendantsEstablished | .treatedAsNoDescendantsForWaiver => .bottom
  | .disputed => fact replacementSource "Nachrücken innerhalb des konkret bezeichneten Stammes ist streitig" .disputed
  | .unknown => gap replacementSource "Nachrückende Abkömmlinge nach der im Gesetz bezeichneten Vergleichslage sind geprüft"

def SubstitutionFile.atLeastOne (s : SubstitutionFile) (r : DescendantExit) : Guard :=
  match s with
  | .candidateList candidates complete | .calculated _ candidates complete _ =>
    .any (((candidates.map (·.person)).eraseDups.map (s.single r ·)) ++ [
      if complete == .yes then .bottom
      else if complete == .disputed then fact replacementSource "Vollständigkeit des konkret geprüften Stamms ist streitig" .disputed
      else gap replacementSource "Der Kreis möglicher Abkömmlinge des konkret ausgeschiedenen Stammvertreters ist vollständig geprüft"])
  | _ => s.single r ""

structure DescendantDeath where
  exit : DescendantExit
  separateEstateOfThisDescendant : String
  deathProvenForThisExactParticipant : Evidence := .unknown
  candidates : SubstitutionFile
  deriving Repr

def DescendantDeath.preconditions (r : DescendantDeath) : Guard := .all [
  r.exit.bound excludedSource,
  fact excludedSource "Der konkret beteiligte Abkömmling ist im angegebenen Zeitpunkt verstorben"
    r.deathProvenForThisExactParticipant]

def DescendantDeath.estateBound (r : DescendantDeath) : Guard :=
  if r.separateEstateOfThisDescendant.isEmpty || r.separateEstateOfThisDescendant == r.exit.context.review.death.estateId then
    gap excludedSource "Die konkrete Nachlassfrage betrifft den eigenen Nachlass des später verstorbenen Abkömmlings"
  else r.preconditions

def DescendantExit.growsFromExit (r : DescendantExit) (statement : Guard) (candidates : SubstitutionFile) (person : String) : Guard :=
  .all [statement,.deny (candidates.atLeastOne r),
    match r.triggered.time with
    | some event => r.priorPositions.forPerson r.context r.previous.person event person accretionSource
    | none => gap accretionSource "Anwachsung und verbleibende Beteiligung sind demselben Zeitpunkt zugeordnet"]

def DescendantExit.growsToSurvivor (r : DescendantExit) (statement : Guard) (candidates : SubstitutionFile) : Guard :=
  .all [statement,.deny (candidates.atLeastOne r),
    match r.triggered.time with
    | some event => .deny (r.priorPositions.anyRemaining r.context r.previous.person event survivingSource)
    | none => gap survivingSource "Geprüfter Kreis der verbleibenden Abkömmlinge ist zum Ausscheidenszeitpunkt festgestellt"]

def DescendantDeath.rules (r : DescendantDeath) (replacement beneficiary : String) : List (Branch String) :=
  let x := r.exit
  let subject := x.context.continuedPool ++ " / " ++ x.previous.share
  let time := x.triggered.time
  [emit "anteil-des-verstorbenen-abkoemmlings-faellt-nicht-in-seinen-nachlass" (subject ++ " / " ++ r.separateEstateOfThisDescendant)
    "Der Anteil des verstorbenen anteilsberechtigten Abkömmlings am fortgesetzten Gesamtgut gehört nicht zu seinem Nachlass."
    [excludedSource] r.estateBound time,
   emit "konkret-qualifizierter-abkoemmling-tritt-an-die-stelle" (subject ++ " / " ++ replacement)
    "Der konkret qualifizierte Abkömmling tritt für den Anteil an die Stelle des verstorbenen Beteiligten."
    [replacementSource] (.all [r.preconditions,r.candidates.single x replacement]) time,
   emit "anteil-waechst-uebrigen-anteilsberechtigten-abkoemmlingen-an" (subject ++ " / " ++ beneficiary)
    "Ohne nachrückende Abkömmlinge wächst der Anteil den konkret übrigen anteilsberechtigten Abkömmlingen an."
    [accretionSource] (x.growsFromExit r.preconditions r.candidates beneficiary) time,
   emit "anteil-waechst-dem-ueberlebenden-ehegatten-an" (subject ++ " / " ++ x.context.review.death.survivor)
    "Sind keine anderen anteilsberechtigten Abkömmlinge vorhanden und rückt niemand nach, wächst der Anteil dem Überlebenden an."
    [survivingSource] (x.growsToSurvivor r.preconditions r.candidates) time]

structure WaiverDeclaration where
  person : String
  share : String
  estate : String
  court : String
  declaration : String
  delivered : Event
  lawfullyPubliclyAuthenticated : Evidence := .unknown
  responsibleProbateCourtForThisEstate : Evidence := .unknown
  representsThisParticipantAndShare : Evidence := .unknown
  deriving Repr

structure WaiverSignature where
  participant : String
  document : String
  atTime : Tick
  individualNotarialInstrument : String
  boundAtConclusion : Evidence := .unknown
  deriving Repr

structure WaiverContract where
  id : String
  share : String
  made : Event
  notarized : Evidence := .unknown
  consentByDepartingParticipant : Evidence := .unknown
  signatures : List WaiverSignature
  deriving Repr

inductive WaiverRoute where
  | declaration (declared : WaiverDeclaration)
  | contract (agreed : WaiverContract)
  | unknown | disputed
  deriving Repr

inductive ProtectionRole where
  | own (actingWithoutListedSpecialProtection : Evidence)
  | parentalCustody (parentOrRepresentative : String) (appointmentAndAuthorization : Evidence)
  | guardian (guardian : String) (appointmentAndAuthorization : Evidence)
  | carer (carer : String) (appointmentAndAuthorization : Evidence)
  | unknown | disputed
  deriving Repr

structure WaiverApproval where
  authority : String
  docket : String
  share : String
  participant : String
  identifiedWaiverDocument : String
  legallyOperativeAt : Event
  competentCourtOfRequiredType : Evidence := .unknown
  grantsApprovalOfThisWaiver : Evidence := .unknown
  otherLegallyEstablishedTimeOfWaiverEffect : Option (Tick × Evidence) := none
  deriving Repr

structure WaiverReview where
  exit : DescendantExit
  route : WaiverRoute
  protection : ProtectionRole
  courtApproval : Option WaiverApproval := none
  deriving Repr

def WaiverReview.identifiedDocument (r : WaiverReview) : Option String :=
  match r.route with | .declaration e => some e.declaration | .contract a => some a.id | _ => none

def WaiverReview.approvalMatches (r : WaiverReview) (source : String) : Guard :=
  let x := r.exit
  match r.courtApproval with
  | some approval =>
    if approval.share != x.previous.share || approval.participant != x.previous.person ||
        r.identifiedDocument != some approval.identifiedWaiverDocument then
      gap source "Gerichtliche Genehmigung ist diesem Verzicht, dieser Person und genau ihrem Anteil zugeordnet"
    else .all [
      .check "Gericht und gerichtliche Genehmigung sind konkret bezeichnet" (!approval.authority.isEmpty && !approval.docket.isEmpty),
      fact source "Der zuständige Gerichtstyp hat genau die hier einschlägige Genehmigungskompetenz"
        approval.competentCourtOfRequiredType,
      fact source "Die konkrete gerichtliche Entscheidung genehmigt gerade diesen Verzicht" approval.grantsApprovalOfThisWaiver,
      approval.legallyOperativeAt.byCutoff source "Die erforderliche gerichtliche Genehmigung ist bis zur Prüfung rechtlich wirksam geworden"
        x.context.review.death.assessedAt]
  | none => gap source "Die für diese Erklärung erforderliche gerichtliche Genehmigung ist geprüft"

def WaiverReview.familyApproval (r : WaiverReview) : Guard :=
  match r.protection with
  | .parentalCustody person established | .guardian person established =>
    .all [
      .check "Sorge- oder vertretungsberechtigte Person ist konkret bezeichnet" !person.isEmpty,
      fact familyApprovalSource "Die konkrete gesetzliche Sorge oder Vormundschaft und relevante Mitwirkung sind festgestellt" established,
      r.approvalMatches familyApprovalSource]
  | .unknown => gap familyApprovalSource "Eine etwa erforderliche familiengerichtliche Genehmigung aufgrund elterlicher Sorge oder Vormundschaft ist geprüft"
  | .disputed => fact familyApprovalSource "Sorge, Vormundschaft oder Genehmigungszuständigkeit sind streitig" .disputed
  | _ => .bottom

def WaiverReview.carerApproval (r : WaiverReview) : Guard :=
  match r.protection with
  | .carer person established => .all [
    .check "Der für den Abkömmling handelnde Betreuer ist konkret bezeichnet" (!person.isEmpty && person != r.exit.previous.person),
    fact careApprovalSource "Der Betreuer ist für das konkrete Verzichtsgeschäft bestellt und zuständig" established,
    r.approvalMatches careApprovalSource]
  | .unknown => gap careApprovalSource "Anwendbarkeit der Genehmigung des zuständigen Betreuungsgerichts ist geprüft"
  | .disputed => fact careApprovalSource "Betreuerstellung oder zugeordnete Genehmigung sind streitig" .disputed
  | _ => .bottom

def WaiverReview.protectionSatisfied (r : WaiverReview) : Guard :=
  match r.protection with
  | .own verified => fact waiverSource "Der Abkömmling konnte den konkret bezeichneten Verzicht ohne die besonders geregelte Vertretungs- und Genehmigungslage erklären"
    verified
  | .parentalCustody .. | .guardian .. => r.familyApproval
  | .carer .. => r.carerApproval
  | .unknown => gap waiverSource "Die rechtlich einschlägigen Sorge-, Vertretungs- und Genehmigungsvoraussetzungen sind geprüft"
  | .disputed => fact waiverSource "Die rechtliche Vertretungs- oder Genehmigungsgrundlage ist streitig" .disputed

def WaiverReview.deliveredWhen (r : WaiverReview) (observed : Event) (source : String) : Guard :=
  let x := r.exit
  .all [observed.byCutoff source "Die konkret bezeichnete Verzichtserklärung oder Vereinbarung ist nachgewiesen"
      x.context.review.death.assessedAt,
    match observed.time,x.triggered.time,x.context.review.death.died.time with
    | some declared,some effective,some first =>
      .check "Eingang oder Vereinbarung liegen nach Fortsetzung und spätestens bei der rechtlichen Wirksamkeit des Verzichts"
        (first ≤ declared && declared ≤ effective)
    | _,_,_ => gap source "Eintritt, tatsächliche Erklärung und rechtliche Wirksamkeit sind zeitlich einander zugeordnet"]

def WaiverReview.effectiveWhen (r : WaiverReview) (original : Event) (source : String) : Guard :=
  let x := r.exit
  let ordinary := fun declared effective => Guard.check
    "Ohne abweichenden gesetzlichen Wirksamkeitszeitpunkt sind Erklärung oder Vertrag und Wirksamkeit derselben Zeitmarke zugeordnet"
    (declared == effective)
  match original.time,x.triggered.time with
  | some declared,some effective =>
    match r.protection,r.courtApproval with
    | .own _,_ => ordinary declared effective
    | .unknown,_ | .disputed,_ => r.protectionSatisfied
    | _,some approval =>
      match approval.legallyOperativeAt.time with
      | some approved =>
        if approved ≤ declared then ordinary declared effective
        else match r.route,r.protection with
        | .declaration _,.carer .. =>
          .check "Nachträglich genehmigte Betreuererklärung wird erst mit Rechtskraft der Genehmigung wirksam"
            (effective == approved)
        | _,_ =>
          match approval.otherLegallyEstablishedTimeOfWaiverEffect with
          | some (date,proved) => .all [
            .check "Die konkret bestätigte gesetzliche Wirksamkeitszeit ordnet genau diesen Verzicht ein" (declared ≤ date && date == effective),
            fact source "Die besondere Wirksamkeitszeit der nachträglichen gerichtlichen Genehmigung ist für diesen Verzicht bestimmt" proved]
          | none => gap source "Der im konkreten Fall maßgebliche Wirkungstag der nachträglichen gerichtlichen Genehmigung ist bestimmt"
      | none => gap source "Der rechtlich maßgebliche Eintritt der Wirkung der gerichtlichen Genehmigung ist konkret belegt"
    | _,none => gap source "Der zeitlich zugeordnete Beschluss des zuständigen Gerichts ist für diesen Verzicht geprüft"
  | _,_ => gap source "Tatsächliche Erklärung und rechtliche Wirksamkeit des Verzichts sind zeitlich zugeordnet"

def WaiverReview.recordedDeclaration (r : WaiverReview) : Guard :=
  let x := r.exit
  let d := x.context.review.death
  match r.route with
  | .declaration e =>
    if e.person != x.previous.person || e.share != x.previous.share || e.estate != d.estateId then
      gap courtDeclarationSource "Die vorgelegte Verzichtserklärung gehört genau diesem Anteil und Nachlassverfahren"
    else .all [
      .check "Verzichtserklärung und konkret zuständiges Gericht sind bezeichnet" (!e.declaration.isEmpty && !e.court.isEmpty),
      e.delivered.byCutoff courtDeclarationSource "Die konkrete Verzichtserklärung ist beim Nachlassgericht eingegangen"
        d.assessedAt,
      (match e.delivered.time,d.died.time with
      | some arrived,some first =>
        .check "Der konkrete Eingang gehört zur ursprünglichen Nachlassangelegenheit nach dem ersten Tod" (first ≤ arrived)
      | _,_ => gap courtDeclarationSource "Eingang und ursprünglicher Todesfall sind zeitlich zugeordnet"),
      fact courtDeclarationSource "Die konkrete Verzichtserklärung wurde öffentlich beglaubigt" e.lawfullyPubliclyAuthenticated,
      fact courtDeclarationSource "Das konkret angerufene Gericht ist für genau den Nachlass des zuerst Verstorbenen zuständig"
        e.responsibleProbateCourtForThisEstate,
      fact courtDeclarationSource "Die konkret abgegebene Verzichtserklärung ist dem bezeichneten Abkömmling und Anteil rechtswirksam zugeordnet"
        e.representsThisParticipantAndShare]
  | .contract _ => .bottom
  | .disputed => fact courtDeclarationSource "Erklärung oder zugeordnetes Nachlassgericht sind streitig" .disputed
  | .unknown => gap courtDeclarationSource "Eine öffentlich beglaubigte Verzichtserklärung gegenüber dem zuständigen Gericht ist geprüft"

def WaiverReview.byDeclaration (r : WaiverReview) : Guard :=
  match r.route with
  | .declaration e =>
    .all [r.exit.bound waiverSource,r.recordedDeclaration,r.protectionSatisfied,r.deliveredWhen e.delivered courtDeclarationSource,
      r.effectiveWhen e.delivered courtDeclarationSource]
  | _ => r.recordedDeclaration

def WaiverContract.partySigned (r : WaiverContract) (name : String) : Guard :=
  match r.made.time with
  | some concluded =>
    let found := r.signatures.filter (fun sig => sig.participant == name && sig.document == r.id &&
      sig.atTime ≤ concluded && !sig.individualNotarialInstrument.isEmpty)
    if found.isEmpty then gap contractSource "Die konkrete notarielle Erklärung dieser Partei ist bis zum Vertragsschluss dieser Vereinbarung zugeordnet"
    else
      let evidence := descendanceEvidence (found.map (·.boundAtConclusion))
      fact contractSource "Der rechtlich zugeordnete notarielle Antrag oder die Annahme dieser konkreten Person war bei Vertragsschluss wirksam"
        evidence
  | none => gap contractSource "Einzelne beurkundete Erklärungen und konkret wirksamer Vertragsschluss sind zeitlich zugeordnet"

def WaiverReview.contractParties (r : WaiverReview) (agreement : WaiverContract) : Guard :=
  let x := r.exit
  let roster := x.priorPositions
  .all [
    fact contractSource "Alle beim konkreten Vertrag rechtlich verbleibenden anteilsberechtigten Abkömmlinge sind vollständig ermittelt"
      roster.allRemainingLegallyIdentified,
    agreement.partySigned x.context.review.death.survivor,
    match agreement.made.time with
    | some t => .all (roster.people.map fun person =>
      let role := roster.forPerson x.context x.previous.person t person contractSource
      .any [.deny role,.all [role,agreement.partySigned person]])
    | none => gap contractSource "Die konkret noch weiter beteiligten Personen sind zum Abschlusszeitpunkt bestimmt"]

def WaiverReview.byContract (r : WaiverReview) : Guard :=
  let x := r.exit
  match r.route with
  | .contract a =>
    if a.share != x.previous.share || a.id.isEmpty then gap contractSource "Der konkret bezeichnete Vertrag betrifft denselben zu verzichtenden Anteil"
    else .all [
      x.bound waiverSource,r.protectionSatisfied,r.deliveredWhen a.made contractSource,r.effectiveWhen a.made contractSource,
      fact contractSource "Die konkrete rechtswirksame Erklärung des verzichtenden Abkömmlings im Vertrag ist festgestellt"
        a.consentByDepartingParticipant,
      r.contractParties a,
      fact notarizationSource "Der konkrete Verzichtsvertrag ist notariell beurkundet" a.notarized]
  | .declaration _ => .bottom
  | .disputed => fact contractSource "Bestand und Beteiligung am konkreten Verzichtsvertrag sind streitig" .disputed
  | .unknown => gap contractSource "Eine wirksame Verzichtsvereinbarung mit sämtlichen erforderlichen Beteiligten ist geprüft"

def WaiverReview.effective (r : WaiverReview) : Guard := .any [r.byDeclaration,r.byContract]

def WaiverReview.effects (r : WaiverReview) (other : String) : List (Branch String) :=
  let x := r.exit
  let key := x.context.continuedPool ++ " / " ++ x.previous.share
  let time := x.triggered.time
  [emit "wirksamer-verzicht-wirkt-wie-tod-ohne-hinterlassene-abkoemmlinge" key
    "Der wirksame Verzicht hat zum Zeitpunkt seiner Wirksamkeit die Folgen eines Ausscheidens durch Tod ohne hinterlassene Abkömmlinge."
    [fictionalExitSource] r.effective time,
   emit "nach-verzicht-waechst-anteil-dem-weiteren-anteilsberechtigten-abkoemmling-an" (key ++ " / " ++ other)
    "Der Anteil wächst aufgrund wirksamen Verzichts den rechtlich verbleibenden anteilsberechtigten Abkömmlingen an."
    [fictionalExitSource,accretionSource] (x.growsFromExit r.effective .treatedAsNoDescendantsForWaiver other) time,
   emit "nach-verzicht-waechst-anteil-ohne-weitere-anteilsberechtigte-dem-ueberlebenden-an" (key ++ " / " ++ x.context.review.death.survivor)
    "Ohne verbleibenden anteilsberechtigten Abkömmling wächst der Anteil durch den wirksamen Verzicht dem Überlebenden an."
    [fictionalExitSource,survivingSource] (x.growsToSurvivor r.effective .treatedAsNoDescendantsForWaiver) time]

def WaiverReview.rules (r : WaiverReview) (other : String) : List (Branch String) :=
  let x := r.exit
  let key := x.context.continuedPool ++ " / " ++ x.previous.share
  let time := x.triggered.time
  let documented := match r.route with
    | .contract a => fact notarizationSource "Die konkrete notarielle Beurkundung des Verzichtsvertrags ist erfasst" a.notarized
    | .declaration _ => .bottom
    | _ => gap notarizationSource "Ein notariell beurkundeter Verzichtsvertrag ist für den Anteil geprüft"
  [emit "anteilsberechtigter-abkoemmling-kann-auf-seinen-anteil-verzichten" key
    "Der tatsächlich anteilsberechtigte Abkömmling kann auf seinen konkret bezeichneten Anteil verzichten."
    [waiverSource] (x.bound waiverSource) time,
   emit "oeffentlich-beglaubigte-verzichtserklaerung-gegenueber-nachlassgericht" key
    "Der Verzicht ist durch die konkret zugeordnete öffentlich beglaubigte Erklärung gegenüber dem zuständigen Nachlassgericht erfolgt."
    [courtDeclarationSource] r.byDeclaration time,
   emit "verzichtsvertrag-mit-ueberlebendem-und-allen-anderen-beteiligten" key
    "Der Anspruch auf den Anteil fällt durch den rechtlich zugeordneten Vertrag mit dem Überlebenden und allen anderen entsprechend beteiligten Abkömmlingen weg."
    [contractSource] r.byContract time,
   emit "notarielle-beurkundung-des-verzichtsvertrags-geprueft" key
    "Der konkret zugeordnete Verzichtsvertrag ist in notarieller Beurkundungsform erfasst."
    [notarizationSource] (.all [x.bound waiverSource,documented]) time,
   emit "familiengerichtliche-genehmigung-bei-sorge-oder-vormundschaft" key
    "Die erforderliche familiengerichtliche Genehmigung ist für genau diesen Verzicht des unter elterlicher Sorge oder Vormundschaft stehenden Abkömmlings eingeordnet."
    [familyApprovalSource] (.all [x.bound waiverSource,r.familyApproval]) time,
   emit "betreuungsgerichtliche-genehmigung-bei-verzicht-durch-betreuer" key
    "Die erforderliche Genehmigung des Betreuungsgerichts ist für genau diesen Verzicht des Betreuers eingeordnet."
    [careApprovalSource] (.all [x.bound waiverSource,r.carerApproval]) time] ++ r.effects other

def WaiverReview.notice (r : WaiverReview) (person : String) : Branch String :=
  let x := r.exit
  let survivor := x.context.review.death.survivor
  emit "nachlassgericht-soll-verzicht-ueberlebendem-und-anderen-mitteilen"
    (x.context.continuedPool ++ " / " ++ x.previous.share ++ " / " ++ person)
    "Das Nachlassgericht soll die konkrete Verzichtserklärung dieser grundsätzlich zu unterrichtenden Person mitteilen."
    [notificationSource] (.all [r.recordedDeclaration,x.context.opened,
      if person == survivor then .top
      else match r.route with
      | .declaration e =>
        match e.delivered.time with
        | some event => x.priorPositions.forPerson x.context x.previous.person event person notificationSource
        | none => gap notificationSource "Die Stellung der zu unterrichtenden Person ist zeitlich zur Verzichtserklärung eingeordnet"
      | _ => .bottom])
    (match r.route with | .declaration e => e.delivered.time | _ => none)

end GermanLegalLean.BGB.ContinuedCommunitySuccession
