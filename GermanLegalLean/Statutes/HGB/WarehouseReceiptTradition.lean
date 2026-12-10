import GermanLegalLean.Statutes.HGB.WarehouseReceiptEffect

namespace GermanLegalLean.HGB.WarehouseReceiptTradition

open BGB.AvoidanceGrounds (Moment)

abbrev firstSource := "hgb.475g.1.1.first-issue-equivalent-to-delivery"
abbrev transferSource := "hgb.475g.1.2.later-transfer-equivalent-to-delivery"

inductive Possession where
  | direct (holdsGoods : Evidence)
  | indirect (intermediary : String) (holdsForKeeper : Evidence)
  | none
  | unresolved
  deriving Repr

def Possession.existsAt (p : Possession) (keeper source : String) : Guard :=
  match p with
  | .direct present => .fact "Der Lagerhalter hat unmittelbaren Besitz am Gut" present [source]
  | .indirect intermediary holds => .all [
    .check "Der Besitzmittler ist eine vom Lagerhalter verschiedene bestimmte Person"
      (!intermediary.isEmpty && intermediary != keeper),
    .fact "Ein Besitzmittler hält dieselbe Sache für den Lagerhalter" holds [source]]
  | .none => .bottom
  | .unresolved => .fact "Der Besitz am Lagergut ist ungeklärt" .unknown [source]

structure PossessionAtAcquisition where
  keeper : String
  goods : String
  instant : Option Moment
  mode : Possession
  deriving Repr

structure Tradition where
  receipt : WarehouseReceiptEffect.Receipt
  acquisition : WarehouseReceiptEffect.Acquisition
  taker : String
  possession : PossessionAtAcquisition
  deriving Repr

def Tradition.eventInstant (t : Tradition) : Option Moment :=
  match t.acquisition with
  | .firstIssue _ observed | .laterTransfer _ observed _ => observed.when?
  | .unresolved => none

def Tradition.possessionAtEvent (t : Tradition) (source : String) : Guard := .all [
  t.receipt.scope,
  .check "Die Besitzprüfung betrifft genau den Lagerhalter und das Gut dieses Lagerscheins"
    (t.possession.keeper == t.receipt.issue.keeperId && t.possession.goods == t.receipt.issue.goodsId),
  match t.eventInstant, t.possession.instant with
  | some transfer, some held =>
    .check "Der Besitz wurde im Zeitpunkt der Begebung oder Übertragung festgestellt"
      (transfer.noLaterThan held && held.noLaterThan transfer)
  | _, _ => .fact "Der maßgebliche Besitzzeitpunkt ist ungeklärt" .unknown [source],
  t.possession.mode.existsAt t.possession.keeper source]

def Tradition.firstEquivalent (t : Tradition) : Guard := .all [
  t.acquisition.firstFor t.receipt t.taker firstSource,
  t.possessionAtEvent firstSource]

def Tradition.transferEquivalent (t : Tradition) : Guard := .all [
  t.acquisition.transferTo t.receipt t.taker transferSource,
  t.possessionAtEvent transferSource]

end GermanLegalLean.HGB.WarehouseReceiptTradition
