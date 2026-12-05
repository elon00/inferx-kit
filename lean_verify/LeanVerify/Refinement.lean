import LeanVerify.Correctness
namespace LeanVerify
def inferx_kitInit : ContractState :=
  { owner := 1, pendingOwner := 2, locked := 1, totalSupply := 0, senderBalance := 0 }
example : (inferx_kitMint inferx_kitInit 2 (2 * inferx_kitUnitCostWei)).isSome = true := by decide
example : inferx_kitMint { inferx_kitInit with locked := 2 } 1 inferx_kitUnitCostWei = none := by decide
example : inferx_kitAcceptOwner inferx_kitInit 0 = none := by decide
end LeanVerify
