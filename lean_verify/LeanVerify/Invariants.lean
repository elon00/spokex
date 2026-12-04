import LeanVerify.Transitions
namespace LeanVerify
def spokexSupplySafe (st : ContractState) : Prop :=
  st.totalSupply <= spokexMaxCap ∧ st.senderBalance <= st.totalSupply
end LeanVerify
