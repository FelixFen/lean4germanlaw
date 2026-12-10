import GermanLegalLean.Statutes.HGB.CommercialAgentStatus

namespace GermanLegalLean.HGB.CommercialAgentContractRecord

abbrev documentSource := "hgb.85.1.either-party-can-request-signed-record"
abbrev contentSource := "hgb.85.1.record-includes-subsequent-agreements"
abbrev exclusionSource := "hgb.85.2.exclusion-of-documentation-right-ineffective"

structure Record where
  signer : String
  authenticSignature : Evidence
  containsTerms : List String
  accuratelyRecordsTerms : Evidence
  deriving Repr

structure Review where
  relationship : CommercialAgentStatus.Relationship
  concluded : Evidence
  requestingParty : String
  agreedTerms : List String
  subsequentTerms : List String
  document : Option Record
  exclusionAgreed : Evidence
  deriving Repr

def Review.counterparty (r : Review) : Option String :=
  let agent := r.relationship.operation.business.operator
  if r.requestingParty == agent then some r.relationship.principal
  else if r.requestingParty == r.relationship.principal then some agent
  else none

def Review.rightToRecord (r : Review) : Guard := .all [
  r.relationship.isCommercialAgent,
  .fact "Der Handelsvertretervertrag ist abgeschlossen" r.concluded [documentSource],
  .check "Das Verlangen stammt von einem der beiden Vertragsteile" r.counterparty.isSome]

def Review.recordSatisfies (r : Review) : Guard := .all [
  r.rightToRecord,
  match r.document, r.counterparty with
  | some d, some other => .all [
    .check "Die Urkunde ist vom anderen Vertragsteil gezeichnet" (d.signer == other),
    .fact "Die Unterschrift ist dieser Partei zuzurechnen" d.authenticSignature [contentSource],
    .check "Alle Vertragsbestimmungen und späteren Vereinbarungen sind aufgenommen"
      ((r.agreedTerms ++ r.subsequentTerms).all d.containsTerms.contains),
    .fact "Die wiedergegebenen Bestimmungen sind inhaltlich richtig" d.accuratelyRecordsTerms [contentSource]]
  | _, _ => .bottom]

def Review.exclusionIneffective (r : Review) : Guard := .all [
  r.rightToRecord, .fact "Die Parteien haben den Anspruch ausgeschlossen" r.exclusionAgreed [exclusionSource]]

end GermanLegalLean.HGB.CommercialAgentContractRecord
