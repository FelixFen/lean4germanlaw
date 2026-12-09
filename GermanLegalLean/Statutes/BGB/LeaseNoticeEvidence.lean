import GermanLegalLean.Statutes.BGB.Receipt

namespace GermanLegalLean.BGB.LeaseNoticeEvidence

/-- The external determination must identify its declaration and addressee independently
    of the use to which the caller puts the timestamp. -/
structure ExternalAccess where
  declaration : String
  addressee : String
  stamp : Stamp
  assignmentLegallyEstablished : Evidence := .unknown
  deriving Repr

inductive Access where
  | fromReceipt (original : Receipt.Case)
  | assessed (verification : ExternalAccess)
  deriving Repr

def Access.verify (a : Access) (declaration addressee : String) (asOf : Tick) (src : String) : Guard × Option Tick :=
  let unbound := Guard.fact "Eigenständiger Zugangsbeleg für genau diese Erklärung und diesen Empfänger" .unknown [src]
  match a with
  | .fromReceipt original =>
    if original.asOf > asOf then (unbound,none) else
      match original.toStamp? declaration addressee with
      | none => (unbound,none)
      | some stamp => (stamp.guard "Rechtlich geprüfter Zugang der bezeichneten Erklärung" asOf,some stamp.time)
  | .assessed e =>
    if e.declaration != declaration || e.addressee != addressee || e.declaration.isEmpty || e.addressee.isEmpty then
      (unbound,none)
    else
      let guard := Guard.all [e.stamp.guard "Extern rechtlich bestimmter Zugang der genau bezeichneten Erklärung" asOf,
        .fact "Zuordnung des externen Belegs genau zu dieser Erklärung und diesem Empfänger ist rechtlich festgestellt"
          e.assignmentLegallyEstablished [src]]
      (guard,if guard.established then some e.stamp.time else none)

def Access.recorded (access : Option Access) (declaration addressee : String) (asOf : Tick) (src : String) : Guard × Option Tick :=
  match access with
  | some a => a.verify declaration addressee asOf src
  | none => (.fact "Rechtlich bestätigter Zugang dieser Erklärung beim bezeichneten Empfänger" .unknown [src],none)

end GermanLegalLean.BGB.LeaseNoticeEvidence
