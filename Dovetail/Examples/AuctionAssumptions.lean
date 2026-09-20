import Dovetail.Examples.AuctionAssurance
import Dovetail.Protocol.Assumptions

noncomputable section
namespace Dovetail.Examples.Auction.Complete

def durableStatePackage : Verification.AssumptionPackage premises where
  name := "durable-state"
  description := "Atomic append and retention of committed state through recovery."
  members := ["atomic-durable-storage"]
  unique_members := by decide
  known := by simp [premises]

def privateServicePackage : Verification.AssumptionPackage premises where
  name := "private-authenticated-service"
  description := "Authenticated participant ports and exactly the declared observations."
  members := ["authenticated-ports", "sealed-server-observations"]
  unique_members := by decide
  known := by simp [premises]

def responsiveServicePackage : Verification.AssumptionPackage premises where
  name := "responsive-service"
  description := "Bounded delivery/recovery windows; this does not assume truthful participants."
  members := ["bounded-service-windows"]
  unique_members := by decide
  known := by simp [premises]

def fundedSettlementPackage : Verification.AssumptionPackage premises where
  name := "funded-settlement"
  description := "Persistent settlement with collectible ledger balances."
  members := ["atomic-durable-storage", "collectible-escrow"]
  unique_members := by decide
  known := by simp [premises]

def assumptionAudit : Verification.AssumptionAudit bundle where
  assurance := assurance
  packages := [durableStatePackage, privateServicePackage, responsiveServicePackage, fundedSettlementPackage]
  unique_packages := by decide

theorem funded_conservation (d : Deployment) (h : fundedSettlementPackage.Holds d) :
    escrowArgument.conclusion d :=
  escrowArgument.of_package fundedSettlementPackage (by simp [escrowArgument, fundedSettlementPackage]) d h
end Dovetail.Examples.Auction.Complete
