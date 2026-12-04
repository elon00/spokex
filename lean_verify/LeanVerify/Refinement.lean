import LeanVerify.Correctness
namespace LeanVerify
def spokexInit : ContractState :=
  { owner := 1, pendingOwner := 2, locked := 1, totalSupply := 0, senderBalance := 0 }
example : (spokexMint spokexInit 2 (2 * spokexUnitCostWei)).isSome = true := by decide
example : spokexMint { spokexInit with locked := 2 } 1 spokexUnitCostWei = none := by decide
example : spokexAcceptOwner spokexInit 0 = none := by decide
end LeanVerify
