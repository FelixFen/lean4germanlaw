import GermanLegalLean.Statutes.HGB.CommercialTransaction

namespace GermanLegalLean.HGB.CommercialRetention

open BGB.AvoidanceGrounds (Observation)

abbrev basicSource := "hgb.369.1.1.retention-for-due-bilateral-commercial-claims"
abbrev documentSource := "hgb.369.1.1.control-through-document-of-title"
abbrev retransferSource := "hgb.369.1.2.retention-when-creditor-owes-retransfer"
abbrev thirdPartySource := "hgb.369.2.1.defences-against-third-party"
abbrev instructionSource := "hgb.369.3.1.conflicting-instruction-or-obligation"
abbrev securitySource := "hgb.369.4.1.suitable-security-averts-exercise"
abbrev suretySource := "hgb.369.4.2.surety-is-not-sufficient-security"

inductive ObjectKind where
  | movable | security | other | unresolved
  deriving Repr

inductive Possession where
  | ordinary (continues : Evidence)
  | billOfLading (canDispose : Evidence)
  | consignmentNote (canDispose : Evidence)
  | warehouseReceipt (canDispose : Evidence)
  | lost | unresolved
  deriving Repr

def Possession.documentControl (p : Possession) : Guard :=
  match p with
  | .billOfLading e | .consignmentNote e | .warehouseReceipt e =>
    .fact "Der Gläubiger kann durch das konkret bezeichnete Papier über den Gegenstand verfügen" e [documentSource]
  | .unresolved => .fact "Eine fortbestehende Verfügungsmöglichkeit mittels Traditionspapier ist festgestellt"
      .unknown [documentSource]
  | _ => .bottom

def Possession.continues (p : Possession) : Guard :=
  match p with
  | .ordinary e => .fact "Der Gläubiger hat den bezeichneten Gegenstand noch im Besitz" e [basicSource]
  | .lost => .bottom
  | _ => p.documentControl

inductive Ownership where
  | debtor
  | creditorFromDebtor
  | creditorFromThirdForDebtor
  | other | unresolved
  deriving Repr

inductive Security where
  | notProvided | surety | other (suitable : Evidence) | unresolved
  deriving Repr

structure Review where
  receivableDeal : CommercialTransaction.Deal
  creditor : CommercialTransaction.Party
  debtor : CommercialTransaction.Party
  claim : String
  item : String
  claimDueAndOwed : Evidence
  objectKind : ObjectKind
  susceptibleToPledge : Evidence
  possessionObtained : Observation
  possessionWithDebtorsWill : Evidence
  possessionFromCommercialDeal : Evidence
  possession : Possession
  ownership : Ownership
  creditorOwesRetransfer : Evidence
  conflictingTimelyInstruction : Evidence
  conflictingAssumedObligation : Evidence
  security : Security
  deriving Repr

def Review.scope (r : Review) (source : String) : Guard := .all [
  r.receivableDeal.occurred source,
  .check "Forderung, Gegenstand und verschiedene Beteiligte sind konkret bezeichnet"
    (!r.claim.isEmpty && !r.item.isEmpty && !r.creditor.id.isEmpty && !r.debtor.id.isEmpty &&
      r.creditor.id != r.debtor.id)]

def Review.commercialClaim (r : Review) : Guard := .all [
  r.scope basicSource,
  r.receivableDeal.isCommercialFor r.creditor,
  r.receivableDeal.isCommercialFor r.debtor,
  .fact "Die Forderung steht dem Gläubiger gegen den Schuldner aus diesem Geschäft zu und ist fällig"
    r.claimDueAndOwed [basicSource]]

def Review.receipt (r : Review) : Guard := .all [
  r.possessionObtained.seen r.receivableDeal.assessment.asOf "Besitzerwerb des Gläubigers am Gegenstand" [basicSource],
  .fact "Der Gegenstand gelangte mit Willen des Schuldners in den Besitz des Gläubigers"
    r.possessionWithDebtorsWill [basicSource],
  .fact "Der Besitzerwerb geschah aufgrund eines Handelsgeschäfts" r.possessionFromCommercialDeal [basicSource]]

def Review.qualifyingPossession (r : Review) : Guard := .all [
  (match r.objectKind with
  | .movable | .security => .top
  | .other => .bottom
  | .unresolved => .fact "Der Gegenstand ist eine bewegliche Sache oder ein Wertpapier" .unknown [basicSource]),
  .fact "Der Gegenstand ist verpfändbar" r.susceptibleToPledge [basicSource],
  r.receipt,
  r.possession.continues]

def Review.ownedByDebtor (r : Review) : Guard :=
  match r.ownership with
  | .debtor => .top
  | .unresolved => .fact "Das Eigentum des Schuldners im für das Zurückbehaltungsrecht maßgeblichen Zeitpunkt ist festgestellt"
      .unknown [basicSource]
  | _ => .bottom

def Review.ownershipWithRetransfer (r : Review) : Guard :=
  match r.ownership with
  | .creditorFromDebtor | .creditorFromThirdForDebtor =>
    .fact "Der Gläubiger schuldet dem Schuldner die Rückübertragung des konkreten Gegenstands"
      r.creditorOwesRetransfer [retransferSource]
  | .unresolved => .fact "Der maßgebliche Eigentumsübergang auf den Gläubiger ist festgestellt"
      .unknown [retransferSource]
  | _ => .bottom

def Review.excludedByConflict (r : Review) : Guard := .any [
  .fact "Die Zurückbehaltung widerspricht einer vor oder bei der Übergabe erteilten Anweisung des Schuldners"
    r.conflictingTimelyInstruction [instructionSource],
  .fact "Die Zurückbehaltung widerspricht einer vom Gläubiger übernommenen Verpflichtung im Umgang mit dem Gegenstand"
    r.conflictingAssumedObligation [instructionSource]]

def Review.withinBasicScope (r : Review) : Guard :=
  .all [r.commercialClaim,r.qualifyingPossession,.any [r.ownedByDebtor,r.ownershipWithRetransfer]]

def Review.retentionRight (r : Review) : Guard :=
  .all [r.withinBasicScope,.deny r.excludedByConflict]

def Review.retainsViaDocument (r : Review) : Guard :=
  .all [r.retentionRight,r.possession.documentControl]

def Review.retainsPendingRetransfer (r : Review) : Guard :=
  .all [r.retentionRight,r.ownershipWithRetransfer]

def Review.conflictDefeatsRetention (r : Review) : Guard :=
  .all [r.withinBasicScope,r.excludedByConflict]

def Review.securityAvertsExercise (r : Review) : Guard := .all [
  r.retentionRight,
  (match r.security with
    | .other e => .fact "Für die konkrete Forderung wurde eine taugliche anderweitige Sicherheit geleistet" e
        [securitySource]
    | .unresolved => .fact "Art und Tauglichkeit der geleisteten Sicherheit sind festgestellt" .unknown [securitySource]
    | _ => .bottom)]

def Review.suretyExcluded (r : Review) : Guard := .all [
  r.retentionRight,
  (match r.security with
  | .surety => .top
  | .unresolved => .fact "Die Sicherheit soll durch einen Bürgen geleistet werden" .unknown [suretySource]
  | _ => .bottom)]

def Review.mayExercise (r : Review) : Guard :=
  .all [r.retentionRight,.deny r.securityAvertsExercise]

structure ThirdParty where
  party : String
  debtorDefencesOpposable : Evidence
  deriving Repr

def Review.effectiveAgainstThird (r : Review) (p : ThirdParty) : Guard := .all [
  r.retentionRight,
  .check "Die bezeichnete Person ist weder Schuldner noch Gläubiger"
    (!p.party.isEmpty && p.party != r.debtor.id && p.party != r.creditor.id),
  .fact "Dem Dritten können die Einwendungen gegen den Herausgabeanspruch des Schuldners entgegengehalten werden"
    p.debtorDefencesOpposable [thirdPartySource]]

end GermanLegalLean.HGB.CommercialRetention
